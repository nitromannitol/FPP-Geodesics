/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Coordinates

/-! # A preserved infinite tracking tube has the completion's direction

A non-access retained region is a bounded strip. It cannot contain an
entire road in the transverse direction. This supplies the deterministic
period invariance used for the joint comparison-world translation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem copyDirection_eq (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Recipes.Integrator.copyDirection I r = direction I (Gauges.copyOrientation I r) := by
  rcases r with ⟨t, q | q⟩ <;> rfl

theorem offsetVector_zero (I : Run P p S) (z : ℤ × ℤ) :
    Gauges.offsetVector I z ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
  simp only [Gauges.offsetVector, Nat.cast_zero, zero_mul, Int.zero_ediv, Prod.zero_eq_mk]

theorem retainedRegion_bound (I : Run P p S) (w : WorldKey) (x : Plane)
    (hkind : w.1 ≠ WorldKind.access) (hx : x ∈ Gauges.retainedRegion I w) :
    |(Gauges.meshPoint I w x).2| ≤ 14 * (I.plan.g.s : ℝ) := by
  have hs : 0 ≤ (I.plan.g.s : ℝ) := by exact_mod_cast I.plan.g.s_pos.le
  unfold Gauges.retainedRegion at hx
  split_ifs at hx with h0 h15 h4 h23
  · change |(Gauges.meshPoint I w x).2| ≤ 3 * (I.plan.g.s : ℝ) at hx
    linarith only [hx, hs]
  · change |(Gauges.meshPoint I w x).2 - 10 * (I.plan.g.s : ℝ)| ≤
      4 * ((I.plan.g.s : ℝ) / 1000) at hx
    apply abs_le.mpr
    have hb := abs_le.mp hx
    constructor <;> linarith only [hb.1, hb.2, hs]
  · change |(Gauges.meshPoint I w x).2| ≤ 4 * ((I.plan.g.s : ℝ) / 1000) at hx
    linarith only [hx, hs]
  · change -3 * (I.plan.g.s : ℝ) ≤ (Gauges.meshPoint I w x).2 ∧
      (Gauges.meshPoint I w x).2 ≤ 13 * (I.plan.g.s : ℝ) at hx
    exact abs_le.mpr ⟨by linarith only [hx.1, hs], by linarith only [hx.2, hs]⟩
  · have hne0 : w.1.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hne1 : w.1.val ≠ 1 := fun h => h15 (Or.inl (Fin.ext h))
    have hne5 : w.1.val ≠ 5 := fun h => h15 (Or.inr (Fin.ext h))
    have hne4 : w.1.val ≠ 4 := fun h => h4 (Fin.ext h)
    have hne2 : w.1.val ≠ 2 := fun h => h23 (Or.inl (Fin.ext h))
    have hne3 : w.1.val ≠ 3 := fun h => h23 (Or.inr (Fin.ext h))
    have he : w.1.val = 6 := by have hi := w.1.isLt; omega
    exact (hkind (Fin.ext he)).elim

theorem retained_access (I : Run P p S) (w : WorldKey) (hkind : w.1 = WorldKind.access) :
    Gauges.retained I w = Set.univ := by
  have hr : Gauges.retainedRegion I w = Set.univ := by
    simp only [Gauges.retainedRegion, hkind, WorldKind.access, WorldKind.primary,
      WorldKind.spare, WorldKind.spareBaseline, WorldKind.primaryBaseline,
      WorldKind.incoming, WorldKind.outgoing]
    norm_num
  ext e
  simp only [Gauges.retained, hr, Set.mem_ofPred_eq, Set.mem_univ, and_self, implies_true,
    ]

theorem ae_zeroPhase_tracking (hPF : IsIIDWeights P F) (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      let R := Gauges.roadAtPhase I r.1.1 r ⟨0, I.plan.phaseSize.pos⟩ ω
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - toPlane (Gauges.nominalOrigin I r)) -
        R.1.2 u • direction I (Gauges.copyOrientation I r))‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
  simpa only [offsetVector_zero, add_zero, copyDirection_eq] using
    Recipes.Integrator.ae_roadAtPhase_tracking hPF I r.1.1 r ⟨0, I.plan.phaseSize.pos⟩

theorem ae_zeroPhase_edges_mem_trackingEdges (hPF : IsIIDWeights P F) (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      let R := Gauges.roadAtPhase I r.1.1 r ⟨0, I.plan.phaseSize.pos⟩ ω
      (⟨s(R.1.1 j, R.1.1 (j+1)), R.2.1 j⟩ : Edge) ∈ Gauges.trackingEdges I r := by
  filter_upwards [ae_zeroPhase_tracking hPF I r] with ω hω
  intro j R
  refine ⟨R.1.1 j, R.1.1 (j+1), rfl, R.1.2 j, 0, ?_⟩
  have hd : (if Gauges.copyOrientation I r = 0 then directionA I.plan.g else directionB I.plan.g) =
      direction I (Gauges.copyOrientation I r) := (copyDirection_eq I r)
  simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul,
    zero_smul, add_zero, hd, P1.walkPoint_int] using hω (j : ℝ)

/-- Only the completion's longitudinal direction can have its entire
tracking tube retained, except in the access world, which retains every edge. -/
theorem direction_of_trackingEdges_subset (hPF : IsIIDWeights P F) (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) (w : WorldKey)
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I w) :
    Gauges.copyOrientation I r = Gauges.orientation w ∨ w.1 = WorldKind.access := by
  by_cases hk : w.1 = WorldKind.access
  · exact Or.inr hk
  left
  by_contra ho
  have ht : Gauges.transverse (Gauges.orientation w) = Gauges.copyOrientation I r := by
    apply Fin.ext
    have ha := (Gauges.orientation w).isLt
    have hb := (Gauges.copyOrientation I r).isLt
    have hne : (Gauges.copyOrientation I r).val ≠ (Gauges.orientation w).val :=
      fun h => ho (Fin.ext h)
    simp only [Gauges.transverse]
    omega
  obtain ⟨ω, htrack, hedges⟩ :=
    ((ae_zeroPhase_tracking hPF I r).and (ae_zeroPhase_edges_mem_trackingEdges hPF I r)).exists
  let R := Gauges.roadAtPhase I r.1.1 r ⟨0, I.plan.phaseSize.pos⟩ ω
  let y := (Gauges.meshPoint I w (toPlane (Gauges.nominalOrigin I r))).2
  let C := 14 * (I.plan.g.s : ℝ) + |y| + 2 * ((I.plan.g.s : ℝ) / 1000)
  obtain ⟨j, hj⟩ := ((P1.road_clock_int_atTop R).eventually
    (eventually_ge_atTop (C + 1))).exists
  have hb := retainedRegion_bound I w (toPlane (R.1.1 j)) hk
    ((hsub (hedges j)) _ _ rfl).1
  have hc := meshPoint_snd_tracking I w R (Gauges.nominalOrigin I r)
    (Gauges.copyOrientation I r) ((I.plan.g.s : ℝ) / 1000) htrack (j : ℝ)
  rw [ht, Pi.single_eq_same, mul_one, P1.walkPoint_int] at hc
  have hc' := (abs_le.mp hc).1
  have hb' := (le_abs_self _).trans hb
  have hy := neg_abs_le y
  dsimp only [C, y] at hj hy
  linarith only [hj, hc', hb', hy]

theorem retained_period_invariant_of_trackingEdges (hPF : IsIIDWeights P F) (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) (w : WorldKey)
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I w) (k : ℤ) (e : Edge) :
    Bridge.edgeShift (k • I.periods (Gauges.copyOrientation I r)) e ∈ Gauges.retained I w ↔
      e ∈ Gauges.retained I w := by
  rcases direction_of_trackingEdges_subset hPF I r w hsub with ho | hk
  · rw [ho]
    exact retained_period_invariant I w k e
  · rw [retained_access I w hk]
    exact Iff.rfl

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
