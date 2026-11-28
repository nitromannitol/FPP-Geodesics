/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Measurable

/-! # The measurable event for exclusion from a defined corner wedge -/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measurableSet_mem_geoSet (x u v : ℤ × ℤ) :
    MeasurableSet {ω : Config | x ∈ geoSet ω u v} := by
  classical
  have heq : {ω : Config | x ∈ geoSet ω u v} =
      ⋃ p : grid.Walk u v, {ω : Config | IsGeodesic ω p ∧ x ∈ p.support} := by
    ext ω
    simp only [geoSet, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun p => ?_
  by_cases hx : x ∈ p.support
  · have hg : MeasurableSet {ω : Config | IsGeodesic ω p} := by
      change MeasurableSet {ω : Config | walkCost ω p = passageTime ω u v}
      exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)
    simpa only [hx, and_true] using hg
  · simp only [hx, and_false, ofPred_false, MeasurableSet.empty]

/-- On the domain of the corner wedge, its existential form in the corner-wedge estimate agrees with the
measurable finite-geodesic test. Proof arguments in the two wedge descriptions are irrelevant. -/
theorem defined_corner_wedge_iff {ω : Config} (hω : IsMetricConfig ω)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
    (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0))
    (v : ℤ × ℤ) :
    (∃ (hω' : IsMetricConfig ω) (hm' : Gm ω 0 ∈ rays ω 0)
      (hp' : Gp ω 0 ∈ rays ω 0) (hn' : Gn ω 0 ∈ rays ω 0)
      (hext' : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
      v ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω' hm' hp' hn' (Or.inr hext')) ↔
        ω ∈ wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) v := by
  constructor
  · rintro ⟨hω', hm', hp', hn', hext', hmem⟩
    exact (mem_wedgeByWalkEvent_iff (a := fun ω => Gm ω 0) (b := fun ω => Gp ω 0)
      hω' hm' hp' hn' hext' v).mpr hmem
  · intro hmem
    exact ⟨hω, hm, hp, hn, hext,
      (mem_wedgeByWalkEvent_iff (a := fun ω => Gm ω 0) (b := fun ω => Gp ω 0)
        hω hm hp hn hext v).mp hmem⟩

/-- The original corner-wedge event has the same probability as a measurable event once its domain
and exterior order hold almost surely. No measurability of exceptional configurations is needed. -/
theorem measure_corner_exclusion_eq (P : Measure Config)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hgeometry : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Gm ω 0 ∈ rays ω 0 ∧
      Gp ω 0 ∈ rays ω 0 ∧ Gn ω 0 ∈ rays ω 0 ∧
      EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)) (u v : ℤ × ℤ) :
    P {ω | 0 ∈ geoSet ω u v ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0)
        (hp : Gp ω 0 ∈ rays ω 0) (hn : Gn ω 0 ∈ rays ω 0)
        (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)} =
      P ({ω | 0 ∈ geoSet ω u v} \
        wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) v) := by
  apply measure_congr
  filter_upwards [hgeometry] with ω hω
  simp only [mem_ofPred_eq, mem_sdiff, defined_corner_wedge_iff hω.1 hω.2.1 hω.2.2.1
    hω.2.2.2.1 hω.2.2.2.2 v]

theorem measurableSet_corner_exclusion
    {Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : Measurable Gm) (hGp : Measurable Gp) (u v : ℤ × ℤ) :
    MeasurableSet ({ω | 0 ∈ geoSet ω u v} \
      wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) v) := by
  exact (measurableSet_mem_geoSet 0 u v).diff (measurableSet_wedgeByWalkEvent _ _
    (fun i => (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGm))
    (fun i => (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGp)) v)

end AhlbergHoffman.A2.PartC.Barrier
