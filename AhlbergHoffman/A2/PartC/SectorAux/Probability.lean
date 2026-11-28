/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Barrier.CornerEvent

/-! # Measurable events for sector geodesic intersections -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC

/-- There are two points outside the radius in the sector whose geodesic meets `K`.
The sector membership is represented by its measurable finite-geodesic test. -/
def sectorProbabilityBadEvent (Gr Gs : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (K : Finset (ℤ × ℤ)) (N : ℕ) : Set Config :=
  ⋃ u : ℤ × ℤ, ⋃ v : ℤ × ℤ,
    {ω | (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖ ∧
      (∃ z ∈ K, z ∈ geoSet ω u v) ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v}

/-- The event of a long sector pair whose geodesic meets `K` is measurable. -/
theorem measurableSet_sectorProbabilityBadEvent
    (Gr Gs : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hGr : Measurable Gr) (hGs : Measurable Gs)
    (K : Finset (ℤ × ℤ)) (N : ℕ) :
    MeasurableSet (sectorProbabilityBadEvent Gr Gs K N) := by
  classical
  have hGrEval (i : ℕ) : Measurable fun ω : Config => Gr ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGr)
  have hGsEval (i : ℕ) : Measurable fun ω : Config => Gs ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGs)
  have hhit (u v : ℤ × ℤ) : MeasurableSet {ω : Config | ∃ z ∈ K, z ∈ geoSet ω u v} := by
    have heq : {ω : Config | ∃ z ∈ K, z ∈ geoSet ω u v} =
        ⋃ z : ℤ × ℤ, if z ∈ K then {ω : Config | z ∈ geoSet ω u v} else ∅ := by
      ext ω
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun z => by
      by_cases hz : z ∈ K
      · simpa [hz] using Barrier.measurableSet_mem_geoSet z u v
      · simp [hz]
  have hWedge (u : ℤ × ℤ) :
      MeasurableSet (Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u) :=
    Barrier.measurableSet_wedgeByWalkEvent _ _ hGrEval hGsEval u
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.iUnion
  intro v
  by_cases hnorm : (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖
  · have heq :
        {ω : Config | (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖ ∧
          (∃ z ∈ K, z ∈ geoSet ω u v) ∧
          ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
          ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v} =
        ({ω : Config | ∃ z ∈ K, z ∈ geoSet ω u v} ∩
          Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u) ∩
          Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, hnorm, true_and]
      constructor
      · rintro ⟨hh, hu, hv⟩
        exact ⟨⟨hh, hu⟩, hv⟩
      · rintro ⟨⟨hh, hu⟩, hv⟩
        exact ⟨hh, hu, hv⟩
    rw [heq]
    exact ((hhit u v).inter (hWedge u)).inter (hWedge v)
  · have heq :
        {ω : Config | (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖ ∧
          (∃ z ∈ K, z ∈ geoSet ω u v) ∧
          ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
          ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false]
      constructor
      · intro h
        exact False.elim (hnorm ⟨h.1, h.2.1⟩)
      · intro h
        exact False.elim h
    rw [heq]
    exact MeasurableSet.empty

end AhlbergHoffman.A2.PartC
