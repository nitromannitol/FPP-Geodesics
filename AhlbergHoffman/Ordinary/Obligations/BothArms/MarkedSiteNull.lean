/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WitnessInduction
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedMeasureFatou
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedSiteNullAuxLimit

/-!
# A marked origin has probability zero

Source: Part I, (12.4) and Sections 12 and 13 (start with (12.3) omitted and m = 0 ... finite induction gives a line satisfying (12.1), (12.3) and (12.4); the marking event is the same for all M; let M → ∞).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A marked origin has probability zero** (Part I, (12.4) and Sections 12 and 13). Under A1, for an arc `(lo, hi, φ, U)`, `n₀`,
a spacing `k ≥ 1` and thresholds `l < h` with `F[0, l] > 0`, `F[0, h] < 1/64` and `0 < δ ≤ h - l`, the probability that
some injective bigeodesic through the origin has (12.1) for `J = φ '' [lo, hi]` and the excess bound `δ` at the row sites
`(i, 0)`, `i ≥ k`, with offsets of (8.0) for `U` and for `-U` at most `(k - 1)/2`, is zero. -/
theorem measure_marked_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (hlh : lo < hi) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane) (hφ : ContinuousOn φ (Icc lo hi))
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
      contactArc μ (φ s) ⊆ U)
    (hU : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (hUd : ∀ u ∈ U, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U)
    (hord : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, s < t → ∀ u ∈ contactArc μ (φ s), ∀ v ∈ contactArc μ (φ t),
      u 0 * v 1 < v 0 * u 1)
    (n₀ k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (l h : ℝ≥0) (hl : 0 < F (Set.Iic l)) (hh : F (Set.Iic h) < 1 / 64)
    (hδh : δ ≤ (h : ℝ) - l) :
    P {ω : Config | (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi) ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi)) ∧
        (∀ i ∈ {i : ℤ | (k : ℤ) ≤ i}, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (0 : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))} = 0 := by
  -- the line condition (12.1) for `J = φ '' [lo, hi]`, as in `measure_isWitness_succ_eq_zero`
  have hJ : IsClosed (φ '' Icc lo hi) := (isCompact_Icc.image_of_continuousOn hφ).isClosed
  have hJs : ∀ f ∈ φ '' Icc lo hi, IsSupporting μ f ∧ ∀ u ∈ contactArc μ f, 0 < u 1 := by
    rintro f ⟨s, hs, rfl⟩
    exact ⟨(hφs s hs).1, fun u hu => (hU1 u ((hφs s hs).2.2.2 hu)).2⟩
  -- the marking event at level `M` (`ofReal_mul_measure_marked_le_of_lines`); the two offset clauses do not depend on `M`
  let E : ℕ → Set Config := fun M : ℕ => {ω : Config | (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧
        q 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi) ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi)) ∧
        (∀ i ∈ {i : ℤ | (k : ℤ) ≤ i}, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (M : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))}
  -- almost surely the line at level `m` upgrades to level `m + 1` (`measure_isWitness_succ_eq_zero`); the offset clauses are unchanged
  have hstep : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ E m → ω ∈ E (m + 1) := by
    rw [ae_all_iff]
    intro m
    have hm := measure_isWitness_succ_eq_zero P hP μ hμ F hPF l h hl hh (φ '' Icc lo hi) hJ hJs (0 : ℤ × ℤ) n₀
      {i : ℤ | (k : ℤ) ≤ i} δ hδ hδh m
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm] with ω hω hmem
    obtain ⟨hline, hA, hB⟩ := hmem
    refine ⟨?_, hA, hB⟩
    by_contra hno
    exact hω ⟨hline, hno⟩
  -- the Fatou bound at every level (`ofReal_mul_measure_marked_le_of_lines`)
  have hfatou : ∀ M : ℕ, ENNReal.ofReal ((M : ℝ) * δ) * P (E M) ≤ ENNReal.ofReal ((k : ℝ) * (hi - lo)) :=
    fun M => ofReal_mul_measure_marked_le_of_lines P hP μ hμ lo hi hlh φ U hφ hφs hU hU1 hUd hord n₀ k hk δ hδ M
  have hC : 0 ≤ (k : ℝ) * (hi - lo) :=
    mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hlh.le)
  -- the level-`0` event is null, and the target event is contained in it
  have h0 : P (E 0) = 0 :=
    MarkedSiteNullAux.measure_eq_zero_of_ofReal_mul_le P (E 0) δ ((k : ℝ) * (hi - lo)) hδ hC
      fun M => (mul_le_mul_right (MarkedSiteNullAux.measure_zero_le_of_ae_forall P E hstep M) _).trans (hfatou M)
  refine measure_mono_null (fun ω hω => ?_) h0
  obtain ⟨⟨q, hq1, hq2, hq3, hq4, hq5, i₁, hq6⟩, hA, hB⟩ := hω
  exact ⟨⟨q, hq1, hq2, hq3, hq4, hq5, i₁, fun i hi N => by simpa only [Nat.cast_zero] using hq6 i hi N⟩, hA, hB⟩

end AhlbergHoffman.Ordinary
