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
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedMeasureFatouAuxDistinct
public import AhlbergHoffman.Ordinary.Obligations.BothArms.DyadicFatouBound
public import AhlbergHoffman.Ordinary.Obligations.BothArms.AdditiveBoundOnMarks
public import AhlbergHoffman.Ordinary.Obligations.Contact.OffsetEvent
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerOffsetEvent

/-!
# The Fatou bound for the marked sites (13.1)

Source: Part I, Section 13 (marks: o = x_i is marked if (12.1) and (12.3) are feasible and 2 H_o(J), 2 H_o(-J) < k; for a fixed M use at each mark its line from (12.4); distinct marks have distinct coefficients; Fatou: Mδ P(0 is marked) ≤ k |r(J)|).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The Fatou bound for the marked sites (13.1)** (Part I, Section 13). Under A1, for an arc `(lo, hi, φ, U)` of
supporting forms, `n₀`, a spacing `k ≥ 1`, `δ > 0` and `M`, let the origin be `M`-marked if some injective bigeodesic
through it has (12.1) for `J = φ '' [lo, hi]`, the excess bound `δ` at the row sites `(i, 0)`, `i ≥ k`, the eventual excess
bound `M δ`, and the offsets of (8.0) for `U` and for `-U` are at most `(k - 1)/2`. Then `M δ P(0 is M-marked) ≤ k (hi - lo)`. -/
theorem ofReal_mul_measure_marked_le_of_lines (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (hlh : lo < hi) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane) (hφ : ContinuousOn φ (Icc lo hi))
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
      contactArc μ (φ s) ⊆ U)
    (hU : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (hUd : ∀ u ∈ U, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U)
    (hord : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, s < t → ∀ u ∈ contactArc μ (φ s), ∀ v ∈ contactArc μ (φ t),
      u 0 * v 1 < v 0 * u 1)
    (n₀ k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ENNReal.ofReal ((M : ℝ) * δ) * P {ω : Config | (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi) ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi)) ∧
        (∀ i ∈ {i : ℤ | (k : ℤ) ≤ i}, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (M : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))} ≤
      ENNReal.ofReal ((k : ℝ) * (hi - lo)) := by
  classical
  let I : Set ℤ := {i | (k : ℤ) ≤ i}
  let J := φ '' Icc lo hi
  let N : Set Config := {ω | (∃ q, MarkedMeasureFatouAux.Witness μ J n₀ I δ M ω q) ∧
    (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
    (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))}
  change ENNReal.ofReal ((M : ℝ) * δ) * P N ≤ ENNReal.ofReal ((k : ℝ) * (hi - lo))
  have hNU : IsCompact {u : Plane | -u ∈ U} := by
    convert hU.neg using 1
    ext u
    simp
  have hNm : MeasurableSet N :=
    (MarkedMeasureFatouAux.measurableSet_exists_witness μ J n₀ I δ M).inter
      ((measurable_confinementEvent_and_shift U hU 0 _).1.inter
        (measurable_confinementEventLower_and_shift _ hNU 0 _).1)
  obtain ⟨qs, hqs, hsel⟩ := exists_measurable_witness_selection μ J n₀ I δ M
  have hw : ∀ ω ∈ N, MarkedMeasureFatouAux.Witness μ J n₀ I δ M ω (qs ω) :=
    fun ω hω => hsel ω hω.1
  let σ : Config → ℝ := fun ω => max lo (min hi (MarkedMeasureFatouAux.coefficient μ (qs ω)))
  have hσ : Measurable σ := measurable_const.max
    (measurable_const.min (MarkedMeasureFatouAux.measurable_coefficient μ qs hqs))
  have hrange : ∀ ω, σ ω ∈ Icc lo hi := fun ω =>
    ⟨le_max_left _ _, max_le hlh.le (min_le_left _ _)⟩
  have hσeq : ∀ ω, MarkedMeasureFatouAux.coefficient μ (qs ω) ∈ Icc lo hi →
      σ ω = MarkedMeasureFatouAux.coefficient μ (qs ω) := by
    intro ω hω
    exact (congrArg (max lo) (min_eq_right hω.2)).trans (max_eq_right hω.1)
  have hg : ∀ᵐ ω ∂P, ω ∈ N → Function.Injective (qs ω) ∧ IsBigeodesic ω (qs ω) ∧ qs ω 0 = 0 ∧
      σ ω ∈ Icc lo hi ∧ BusemannLinearTo ω (fun j : ℕ => qs ω j) (φ (σ ω)) ∧
      BusemannLinearTo ω (fun j : ℕ => qs ω (-(j : ℤ))) (-φ (σ ω)) ∧
      dir (fun j : ℕ => qs ω j) ⊆ contactArc μ (φ (σ ω)) ∧
      dir (fun j : ℕ => qs ω (-(j : ℤ))) ⊆ contactArc μ (-φ (σ ω)) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) := by
    filter_upwards [MarkedMeasureFatouAux.ae_witness_slope P hP μ hμ lo hi φ hφ
      (fun s hs => (hφs s hs).2.1) n₀ I δ M] with ω hω hmark
    have hh := hw ω hmark
    have hs := hω (qs ω) hh
    rw [← hσeq ω hs.1] at hs
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
      hmark.2.1, hmark.2.2⟩
  let θ := Shape.shift ((k : ℤ), 0)
  obtain ⟨F, hF, hPF⟩ := hP.broaderLaw.exists_isIIDWeights
  have hθ : MeasurePreserving θ P P := Shape.measurePreserving_shift hPF _
  let A : ℝ → ℝ → Config → ℕ → ℕ → ℝ := fun α β =>
    if h : lo ≤ α ∧ α ≤ β ∧ β ≤ hi then
      Classical.choose (exists_additive_bound_of_marked_lines P hP.broaderLaw μ hμ lo hi hlh φ U hφ
        hφs hU hU1 hUd hord k hk θ rfl N qs σ hg α β h.1 h.2.1 h.2.2)
    else fun _ _ _ => 0
  have hAs : ∀ α β (h : lo ≤ α ∧ α ≤ β ∧ β ≤ hi),
      (∀ ω i j l, i ≤ j → j ≤ l → A α β ω i j + A α β ω j l = A α β ω i l) ∧
      (∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A α β ω i j ≤ ((j - i : ℕ) : ℝ) * ((k : ℝ) * (β - α)) + N' * ε N') ∧
      ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N → α < σ (θ^[i] ω) → σ (θ^[i] ω) < β →
        α < σ (θ^[j] ω) → σ (θ^[j] ω) < β →
          MarkedMeasureFatouAux.excess k qs (θ^[i] ω) (j - i) ≤ A α β ω i j := by
    intro α β h
    dsimp only [A]
    rw [dite_eq_left h]
    exact Classical.choose_spec (exists_additive_bound_of_marked_lines P hP.broaderLaw μ hμ lo hi hlh φ U hφ
      hφs hU hU1 hUd hord k hk θ rfl N qs σ hg α β h.1 h.2.1 h.2.2)
  apply ofReal_mul_measure_marked_le P θ hθ N hNm σ hσ (MarkedMeasureFatouAux.excess k qs)
    (MarkedMeasureFatouAux.measurable_excess k qs hqs) (MarkedMeasureFatouAux.excess_nonneg k qs)
    lo hi k ((M : ℝ) * δ) hlh.le (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ.le) A
  · intro α β ω i j l hij hjl
    by_cases h : lo ≤ α ∧ α ≤ β ∧ β ≤ hi
    · exact (hAs α β h).1 ω i j l hij hjl
    · simp only [A, dite_eq_right h, add_zero]
  · intro α β ha hab hb
    exact (hAs α β ⟨ha, hab, hb⟩).2.1
  · intro α β ha hab hb
    exact (hAs α β ⟨ha, hab, hb⟩).2.2
  · exact fun ω _ => hrange ω
  · filter_upwards [hg, MarkedMeasureFatouAux.ae_no_division P hP μ hμ lo hi φ
      (fun s hs => (hφs s hs).1)] with ω hω hn hmark t l heq
    exact hn t l (σ ω) (hrange ω) heq ⟨qs ω, (hω hmark).2.1, (hω hmark).2.2.2.2.1⟩
  · apply MarkedMeasureFatouAux.ae_distinct_coefficients P hP μ hμ lo hi φ
      (fun s hs => ⟨(hφs s hs).1, (hφs s hs).2.2.1⟩) k hk δ hδ N qs σ hθ
    filter_upwards [hg] with ω hω hmark
    have hh := hw ω hmark
    have hs := hω hmark
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hrange ω, hs.2.2.2.2.1,
      fun i hi n => by simpa only [zero_add] using hh.2.2.2.2.1 i hi n⟩
  · exact ae_of_all _ fun ω hmark => by
      obtain ⟨i₁, he⟩ := (hw ω hmark).2.2.2.2.2
      refine ⟨i₁.toNat, fun j hj => MarkedMeasureFatouAux.le_excess k qs ω j _ ?_⟩
      intro n
      have hij : i₁ ≤ (j : ℤ) * (k : ℤ) := by
        have h₁ : i₁ ≤ (j : ℤ) := by omega
        have h₂ : (1 : ℤ) ≤ k := by exact_mod_cast hk
        nlinarith [Int.natCast_nonneg j]
      simpa only [zero_add] using he ((j : ℤ) * (k : ℤ)) hij n

end AhlbergHoffman.Ordinary
