/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchingProbabilityBoundAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchingProbabilityBoundAuxShift
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MeasurableBranchingEvent
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchCountOnBoundary
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics

/-!
# Assembly of the branching bound (10.1)

Pathwise, on the almost sure event of unique geodesics, the number of branching vertices in the box of radius `n` is
at most the number of pairs `(a, b)` of boundary sites with `b` retained for `a`, and each such pair lies in a
measurable weight event. Integrating, translating, and counting the boundary sites gives the bound.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux

/-- Pathwise bound on the number of branching vertices in the box of radius `n`. -/
theorem sum_indicator_branchingSet_le (ω : Config)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) (n R : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ Shape.box n, (branchingSet x).indicator (1 : Config → ℝ≥0∞) ω ≤
      ∑ a ∈ boundary n, ∑ b ∈ boundary n, (weightEvent R a b).indicator (1 : Config → ℝ≥0∞) ω := by
  classical
  have hcount := encard_branching_le_sum ω huniq n hn
  have hS : {x : ℤ × ℤ | Shape.supNorm x ≤ n ∧ ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} = ↑((Shape.box n).filter (fun x => ω ∈ branchingSet x)) := by
    ext x
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨Shape.mem_box h.1, h.2⟩, fun h => ⟨supNorm_le_iff_mem_box.2 h.1, h.2⟩⟩
  rw [hS, Set.encard_coe_eq_coe_finsetCard] at hcount
  have hnat : ((Shape.box n).filter (fun x => ω ∈ branchingSet x)).card ≤
      ∑ a ∈ boundary n, ∑ b ∈ boundary n, if b ∈ retSet ω n a then 1 else 0 := by
    have h1 := Nat.cast_le.1 hcount
    refine h1.trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← ncard_retSet]
    exact Nat.sub_le _ _
  have hsum : ∑ x ∈ Shape.box n, (branchingSet x).indicator (1 : Config → ℝ≥0∞) ω =
      (((Shape.box n).filter (fun x => ω ∈ branchingSet x)).card : ℝ≥0∞) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Set.indicator_apply]
  rw [hsum]
  calc (((Shape.box n).filter (fun x => ω ∈ branchingSet x)).card : ℝ≥0∞)
      ≤ ((∑ a ∈ boundary n, ∑ b ∈ boundary n, if b ∈ retSet ω n a then 1 else 0 : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.2 hnat
    _ = ∑ a ∈ boundary n, ∑ b ∈ boundary n, (((if b ∈ retSet ω n a then 1 else 0 : ℕ)) : ℝ≥0∞) := by
        push_cast
        rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ retSet ω n a
        · rw [Set.indicator_of_mem (mem_weightEvent_of_mem_retSet R hb)]
          simp [hb]
        · simp [hb]

/-- The branching bound (10.1), assembled from the pathwise count, stationarity and the boundary counts. -/
theorem branching_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (n R : ℕ) (hn : 1 ≤ n) :
    (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * P {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = 0 ∧ q 0 = 0 ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} ≤
      ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) *
        ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖},
          P {ω : Config | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} := by
  classical
  have hgeo := ae_forall_pos_and_existsUnique_isGeodesic P hP
  obtain ⟨F, hFprob, hIID, -, -⟩ := hP
  set α : ℝ≥0∞ := ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖}, P (excessEvent R z) with hα
  have hmeasB : ∀ x, MeasurableSet (branchingSet x) := fun x => measurableSet_exists_branching x
  have hcount : ∀ᵐ ω ∂P, ∑ x ∈ Shape.box n, (branchingSet x).indicator (1 : Config → ℝ≥0∞) ω ≤
      ∑ a ∈ boundary n, ∑ b ∈ boundary n, (weightEvent R a b).indicator (1 : Config → ℝ≥0∞) ω := by
    filter_upwards [hgeo] with ω hω
    exact sum_indicator_branchingSet_le ω hω.2 n R hn
  have hterm : ∀ a b : ℤ × ℤ, P (weightEvent R a b) ≤ (if ‖toPlane (b - a)‖ < (R : ℝ) then 1 else 0) + α :=
    fun a b => measure_weightEvent_le hIID R a b
  calc (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * P (branchingSet 0)
      = ∑ x ∈ Shape.box n, P (branchingSet x) := by
        rw [Finset.sum_congr rfl (fun x _ => measure_branchingSet hIID x), Finset.sum_const,
          Shape.card_box, nsmul_eq_mul]
    _ = ∑ x ∈ Shape.box n, ∫⁻ ω, (branchingSet x).indicator (1 : Config → ℝ≥0∞) ω ∂P := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_indicator_one (hmeasB x)]
    _ = ∫⁻ ω, ∑ x ∈ Shape.box n, (branchingSet x).indicator (1 : Config → ℝ≥0∞) ω ∂P :=
        (lintegral_finsetSum _ fun x _ => measurable_const.indicator (hmeasB x)).symm
    _ ≤ ∫⁻ ω, ∑ a ∈ boundary n, ∑ b ∈ boundary n,
          (weightEvent R a b).indicator (1 : Config → ℝ≥0∞) ω ∂P := lintegral_mono_ae hcount
    _ = ∑ a ∈ boundary n, ∑ b ∈ boundary n, P (weightEvent R a b) := by
        have hm : ∀ a b : ℤ × ℤ, Measurable ((weightEvent R a b).indicator (1 : Config → ℝ≥0∞)) :=
          fun a b => measurable_const.indicator (measurableSet_weightEvent R a b)
        rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ (fun b _ => hm a b))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [lintegral_finsetSum _ (fun b _ => hm a b)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [lintegral_indicator_one (measurableSet_weightEvent R a b)]
    _ ≤ ∑ a ∈ boundary n, ∑ b ∈ boundary n, ((if ‖toPlane (b - a)‖ < (R : ℝ) then 1 else 0) + α) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = ∑ a ∈ boundary n, ((((boundary n).filter (fun b => ‖toPlane (b - a)‖ < (R : ℝ))).card : ℝ≥0∞) +
          ((boundary n).card : ℝ≥0∞) * α) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ boundary n, ((((2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + ((16 * n : ℕ) : ℝ≥0∞) * α) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [card_boundary hn]
        gcongr
        exact_mod_cast card_filter_lt_le n R a
    _ = ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) * α := by
        rw [Finset.sum_const, card_boundary hn, nsmul_eq_mul]
        push_cast
        ring

end AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux
