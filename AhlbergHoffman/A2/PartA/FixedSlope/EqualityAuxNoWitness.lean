/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxCov
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxMeasurable
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxRows
public import AhlbergHoffman.A2.PartA.FixedSlope.RecurrenceAux
public import AhlbergHoffman.A2.PartA.FixedSlope.WitnessAux

/-!
# Fixed-slope uniqueness: no positive discrepancy witness

For each sign and threshold, almost surely no environment carries a candidate ray whose adjacent
boundary increment exceeds the reference increment by the threshold. The proof applies the
measurable witness selection and the recurrence estimate to the translated witnesses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_no_witness
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ, κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (G : Config → Z2 → ℕ → Z2)
    (B : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBm : ∀ x y, Measurable (fun ω => B ω x y))
    (hBcov : ∀ᵐ ω ∂P, ∀ i j : ℤ,
      B (latticeShift (fixedTau n) ω) (p i) (p j) = B ω (p (i + 1)) (p (j + 1)))
    (hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω) (hties : ∀ᵐ ω ∂P, fixedNoTies ω)
    (hshape : ∀ᵐ ω ∂P, R418.UniformShape μ ω)
    (hS : ∀ᵐ ω ∂P, ∃ m : ℝ, Tendsto (fun j : ℤ =>
      (fixedBoundarySum (fun k =>
        (fixedRestrictedTime ω (fixedHalfPlane n a) (p k) (p (k + 1))).toReal) j - m * j) /
        |(j : ℝ)|) cofinite (𝓝 0))
    (hfwd : ∀ᵐ ω ∂P, ∀ v : Z2, ∀ g ∈ rays ω v, BusemannLinearTo ω g r →
      Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hG0 : ∀ᵐ ω ∂P, G ω 0 ∈ rays ω (G ω 0 0) ∧ BusemannLinearTo ω (G ω 0) r)
    (hRef : ∀ᵐ ω ∂P, ∃ R0 : ℕ → fixedHalfPlane n a,
      fixedRestrictedRay ω (fixedHalfPlane n a) R0 ∧
      Coalesce (fixedUnderlying R0) (G ω 0) ∧
      fixedRestrictedLimits ω (fixedHalfPlane n a) R0 (B ω))
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ¬ ∃ y, (ω, y) ∈ fixedWitnessRelation n a p r B σ ε := by
  classical
  obtain ⟨T, hTdef⟩ : ∃ T : Config ≃ᵐ Config, T = Shape.shift (fixedTau n) := ⟨_, rfl⟩
  have : Nonempty (fixedWitnessSpace (fixedHalfPlane n a)) :=
    ⟨(fun _ => p 0, fun _ _ => 0, fun _ _ => 0)⟩
  have := fixed_standardBorel_witnessSpace n a
  have hE := measurableSet_fixedWitnessRelation n a p r B hBm σ ε
  obtain ⟨hnm, f, hf, hfE⟩ :=
    exists_aemeasurable_fixed_witness P (fixedWitnessRelation n a p r B σ ε) hE
  obtain ⟨A, hAsup, hAm, hAae⟩ := hnm.exists_measurable_superset_ae_eq
  have hf'm : Measurable (hf.mk f) := hf.measurable_mk
  have hff' : f =ᵐ[P] hf.mk f := hf.ae_eq_mk
  set f' := hf.mk f with hf'def
  have hWit : ∀ᵐ ω ∂P, ω ∈ A → (ω, f' ω) ∈ fixedWitnessRelation n a p r B σ ε := by
    filter_upwards [hAae.mem_iff, hfE, hff'] with ω h1 h2 h3 hA
    have := h2 (h1.1 hA)
    rw [h3] at this
    exact this
  have hmpshift : ∀ z : Z2, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hT : MeasurePreserving (T : Config → Config) P P := by
    have := hmpshift (fixedTau n)
    rw [hTdef]
    rwa [latticeShift_eq_shift] at this
  have hTz : ∀ (i : ℤ) (ω : Config), (T.toEquiv ^ i) ω = latticeShift (i • fixedTau n) ω := by
    intro i ω
    rw [hTdef]
    exact fixed_zpow_shift_apply n i ω
  -- the array of discrepancies
  let d : Config → ℤ → ℤ → ℝ := fun ω i k =>
    σ * ((f' ((T.toEquiv ^ i) ω)).2.2 (p (k - i)) (p (k - i + 1)) -
      B ((T.toEquiv ^ i) ω) (p (k - i)) (p (k - i + 1)))
  have hd : ∀ i k, Measurable (fun ω => d ω i k) := by
    intro i k
    have hTi : Measurable (fun ω => (T.toEquiv ^ i) ω) := AhlbergHoffman.measurable_zpow T i
    have h1 : Measurable fun ω => (f' ((T.toEquiv ^ i) ω)).2.2 (p (k - i)) (p (k - i + 1)) :=
      ((measurable_pi_apply (p (k - i + 1))).comp ((measurable_pi_apply (p (k - i))).comp
        (measurable_snd.comp (measurable_snd.comp hf'm)))).comp hTi
    exact (h1.sub ((hBm _ _).comp hTi)).const_mul σ
  have hcov : ∀ᵐ ω ∂P, ∀ l i k : ℤ, d ((T.toEquiv ^ l) ω) i k = d ω (i + l) (k + l) := by
    refine Eventually.of_forall (fun ω l i k => ?_)
    have e : (T.toEquiv ^ i) ((T.toEquiv ^ l) ω) = (T.toEquiv ^ (i + l)) ω := by
      rw [zpow_add]; rfl
    have e2 : k + l - (i + l) = k - i := by ring
    simp only [d, e, e2]
  have hWitAll : ∀ᵐ ω ∂P, ∀ i : ℤ, (T.toEquiv ^ i) ω ∈ A →
      ((T.toEquiv ^ i) ω, f' ((T.toEquiv ^ i) ω)) ∈ fixedWitnessRelation n a p r B σ ε := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_zpow T hT i).quasiMeasurePreserving.ae hWit
  have hBcovAll := fixed_B_cov_zpow hmpshift n a p hBcov
  have hboth : ∀ᵐ ω ∂P,
      (∀ i : ℤ, (T.toEquiv ^ i) ω ∈ A →
        (∀ k : ℤ, 0 ≤ d ω i k) ∧ ε < d ω i i ∧
        Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω i k) / (2 * N + 1))
          atTop (𝓝 0)) ∧
      (∀ i j : ℤ, (T.toEquiv ^ i) ω ∈ A → (T.toEquiv ^ j) ω ∈ A →
        (∀ k : ℤ, d ω i k ≤ d ω j k) ∨ (∀ k : ℤ, d ω j k ≤ d ω i k)) := by
    filter_upwards [hmetric, hties, hshape, hS, hfwd, hG0, hRef, hWitAll, hBcovAll]
      with ω hω hti hsh hSω hfw hG0ω hRefω hWitω hCovω
    obtain ⟨R0, hR0, hcR0, hBref⟩ := hRefω
    have hEsc : ∀ g : ℕ → fixedHalfPlane n a, IsRay ω (fixedUnderlying g) →
        BusemannLinearTo ω (fixedUnderlying g) r →
        Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop :=
      fun g hg hl => hfw (fixedUnderlying g 0) (fixedUnderlying g) ⟨rfl, hg⟩ hl
    have hR0f : Tendsto (fun k => normalCoord n (R0 k : Z2)) atTop atTop :=
      fixed_normal_tendsto_of_coalesce n (hfw (G ω 0 0) (G ω 0) hG0ω.1 hG0ω.2)
        (coalesce_symmetric hcR0)
    have hbound := fixed_boundary_sum_bound hω hti n hn a p
    have hdriftRef : fixedBoundaryDrift r n p (B ω) :=
      fixed_drift_of_coalesce_linear hω μ hsh r hr n hn hpos κ hκ hgap a p hp _ hbound hSω
        (G ω 0) hG0ω.1 hG0ω.2 R0 hcR0 (B ω) hBref
    -- the column attached to an active index
    have hcolumn : ∀ i : ℤ, (T.toEquiv ^ i) ω ∈ A →
        ∃ (g : ℕ → fixedHalfPlane n a) (B' : fixedHalfPlane n a → fixedHalfPlane n a → ℝ),
          IsRay ω (fixedUnderlying g) ∧ BusemannLinearTo ω (fixedUnderlying g) r ∧
          fixedRestrictedLimits ω (fixedHalfPlane n a) g B' ∧
          (∀ k : ℤ, d ω i k = σ * (B' (p k) (p (k + 1)) - B ω (p k) (p (k + 1)))) ∧
          ε < d ω i i := by
      intro i hi
      have hW := hWitω i hi
      obtain ⟨hray, hbus, hlinb, hlim, hpos0⟩ := hW
      have hshift : (T.toEquiv ^ i) ω = latticeShift (i • fixedTau n) ω := by
        exact hTz i ω
      obtain ⟨g', B', hray', hlin', hlim', hidx⟩ := fixed_cand_shift n a p hp r i ω
        (f' ((T.toEquiv ^ i) ω)).1 (f' ((T.toEquiv ^ i) ω)).2.2
        (by rw [← hshift]; exact hray) (by rw [← hshift]; exact ⟨_, hbus, hlinb⟩)
        (by rw [← hshift]; exact hlim)
      have hdform : ∀ k : ℤ, d ω i k = σ * (B' (p k) (p (k + 1)) - B ω (p k) (p (k + 1))) := by
        intro k
        have h1 := hidx k (k + 1)
        rw [show k + 1 - i = k - i + 1 by ring] at h1
        have h2 : B ((T.toEquiv ^ i) ω) (p (k - i)) (p (k - i + 1)) =
            B ω (p k) (p (k + 1)) := by
          rw [hshift, hCovω i (k - i) (k - i + 1), show k - i + i = k by ring,
            show k - i + 1 + i = k + 1 by ring]
        simp only [d]
        rw [h2, h1]
      refine ⟨g', B', hray', hlin', hlim', hdform, ?_⟩
      have h3 : B ((T.toEquiv ^ i) ω) (p (i - i)) (p (i - i + 1)) =
          B ω (p i) (p (i + 1)) := by
        rw [hshift, hCovω i (i - i) (i - i + 1), show i - i + i = i by ring,
          show i - i + 1 + i = i + 1 by ring]
      have h4 : d ω i i = σ * ((f' ((T.toEquiv ^ i) ω)).2.2 (p 0) (p 1) -
          B ((T.toEquiv ^ i) ω) (p 0) (p 1)) := by
        simp only [d, sub_self, zero_add]
      rw [h4]
      exact hpos0
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨g, B', hray, hlin, hlim, hform, hεd⟩ := hcolumn i hi
      have hpos' : 0 < σ * (B' (p i) (p (i + 1)) - B ω (p i) (p (i + 1))) := by
        rw [← hform i]; linarith
      have hnn := fixed_row_nonneg hω hti n hn a p hp g R0 B' (B ω) hray (hEsc g hray hlin)
        hlim hR0 hR0f hBref σ hσ i hpos'
      refine ⟨fun k => by rw [hform k]; exact hnn k, hεd, ?_⟩
      have hdrift : fixedBoundaryDrift r n p B' :=
        fixed_drift_of_linear hω μ hsh r hr n hn hpos κ hκ hgap a p hp _ hbound hSω g hray hlin
          B' hlim
      have hc := fixed_cesaro_of_drift r p B' (B ω) (fixedRestrictedLimits_cocycle hlim)
        (fixedRestrictedLimits_cocycle hBref) (fixedRestrictedLimits_self hlim)
        (fixedRestrictedLimits_self hBref) hdrift hdriftRef σ
      refine hc.congr (fun N => ?_)
      simp only [hform]
    · intro i j hi hj
      obtain ⟨g₁, B₁, hray₁, hlin₁, hlim₁, hform₁, -⟩ := hcolumn i hi
      obtain ⟨g₂, B₂, hray₂, hlin₂, hlim₂, hform₂, -⟩ := hcolumn j hj
      rcases fixed_row_compare hω hti n hn a p hp g₁ g₂ B₁ B₂ (B ω) hray₁ hray₂
        (hEsc g₁ hray₁ hlin₁) (hEsc g₂ hray₂ hlin₂) hlim₁ hlim₂ σ hσ with h | h
      · exact Or.inl (fun k => by rw [hform₁ k, hform₂ k]; exact h k)
      · exact Or.inr (fun k => by rw [hform₁ k, hform₂ k]; exact h k)
  have hA : P A = 0 :=
    measure_eq_zero_of_fixed_ordered_discrepancies T hT A hAm ε hε d hd hcov
      (hboth.mono fun ω h => h.1) (hboth.mono fun ω h => h.2)
  have hA0 : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.mp hA
  filter_upwards [hA0] with ω hω ⟨y, hy⟩
  exact hω (hAsup ⟨y, hy⟩)

end AhlbergHoffman.A2.PartA
