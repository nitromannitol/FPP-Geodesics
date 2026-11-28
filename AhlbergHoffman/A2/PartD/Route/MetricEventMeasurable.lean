/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# The metric event is Borel

The set of configurations satisfying `IsMetricConfig` is a countable Boolean combination of
measurable events: positivity of the countably many edge weights, finiteness of the balls
(equivalently, containment in a box, for integer radii), and unique geodesics between every pair
of the countably many vertices (countably many walks, measurable walk cost and passage time).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

private instance metricEventCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

private theorem metricEvent_finite_iff (s : Set (ℤ × ℤ)) :
    s.Finite ↔ ∃ R : ℕ, ∀ y ∈ s, (y.1.natAbs ⊔ y.2.natAbs) ≤ R := by
  constructor
  · intro hs
    obtain ⟨R, hR⟩ := ((hs.image fun y : ℤ × ℤ => y.1.natAbs ⊔ y.2.natAbs).bddAbove)
    exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
  · rintro ⟨R, hR⟩
    refine (Set.finite_Icc ((-(R : ℤ), -(R : ℤ)) : ℤ × ℤ) ((R : ℤ), (R : ℤ))).subset fun y hy => ?_
    have h := hR y hy
    have h1 : y.1.natAbs ≤ R := le_trans le_sup_left h
    have h2 : y.2.natAbs ≤ R := le_trans le_sup_right h
    simp only [mem_Icc]
    rw [Prod.le_def, Prod.le_def]
    simp only
    omega

private theorem metricEvent_measurable_passage (x y : ℤ × ℤ) :
    Measurable fun ω : Config => (passageTime ω x y : ℝ) :=
  (Shape.measurable_passageTime x y).coe_nnreal_real

private theorem metricEvent_measurableSet_geodesic {u v : ℤ × ℤ} (p : grid.Walk u v) :
    MeasurableSet {ω : Config | IsGeodesic ω p} := by
  change MeasurableSet {ω : Config | walkCost ω p = passageTime ω u v}
  exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)

theorem measurableSet_isMetricConfig_proof : MeasurableSet {ω : Config | IsMetricConfig ω} := by
  classical
  have hpos : MeasurableSet {ω : Config | ∀ e : Edge, 0 < ω e} := by
    have : {ω : Config | ∀ e : Edge, 0 < ω e} = ⋂ e : Edge, {ω | 0 < ω e} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun e =>
      measurableSet_lt measurable_const (measurable_pi_apply e)
  have hfin : MeasurableSet {ω : Config | ∀ (x : ℤ × ℤ) (r : ℝ),
      {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite} := by
    have : {ω : Config | ∀ (x : ℤ × ℤ) (r : ℝ), {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite} =
        ⋂ x : ℤ × ℤ, ⋂ n : ℕ, ⋃ R : ℕ, ⋂ y : ℤ × ℤ,
          {ω : Config | R < (y.1.natAbs ⊔ y.2.natAbs) → ¬ (passageTime ω x y : ℝ) ≤ n} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · intro h x n
        obtain ⟨R, hR⟩ := (metricEvent_finite_iff _).1 (h x n)
        exact ⟨R, fun y hlt hle => absurd (hR y hle) (not_le.2 hlt)⟩
      · intro h x r
        obtain ⟨R, hR⟩ := h x ⌈r⌉₊
        rw [metricEvent_finite_iff]
        refine ⟨R, fun y hy => ?_⟩
        by_contra hlt
        exact hR y (not_le.1 hlt) (hy.trans (Nat.le_ceil r))
    rw [this]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun R => MeasurableSet.iInter fun y => ?_
    by_cases hlt : R < (y.1.natAbs ⊔ y.2.natAbs)
    · have : {ω : Config | R < (y.1.natAbs ⊔ y.2.natAbs) → ¬ (passageTime ω x y : ℝ) ≤ n} =
          {ω : Config | (n : ℝ) < passageTime ω x y} := by
        ext ω; simp [hlt]
      rw [this]
      exact measurableSet_lt measurable_const (metricEvent_measurable_passage x y)
    · simp [hlt]
  have huniq : MeasurableSet {ω : Config | ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p} := by
    have : {ω : Config | ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p} =
        ⋂ u : ℤ × ℤ, ⋂ v : ℤ × ℤ, ⋃ p : grid.Walk u v,
          ({ω : Config | IsGeodesic ω p} ∩
            ⋂ q : grid.Walk u v, {ω : Config | IsGeodesic ω q → q = p}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
      rfl
    rw [this]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iUnion fun p => (metricEvent_measurableSet_geodesic p).inter ?_
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q = p
    · simp [hq]
    · have : {ω : Config | IsGeodesic ω q → q = p} = {ω : Config | IsGeodesic ω q}ᶜ := by
        ext ω; simp [hq]
      rw [this]
      exact (metricEvent_measurableSet_geodesic q).compl
  have : {ω : Config | IsMetricConfig ω} = {ω : Config | ∀ e : Edge, 0 < ω e} ∩
      {ω : Config | ∀ (x : ℤ × ℤ) (r : ℝ), {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite} ∩
      {ω : Config | ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, IsMetricConfig, and_assoc]
  rw [this]
  exact (hpos.inter hfin).inter huniq

end AhlbergHoffman.A2.PartD
