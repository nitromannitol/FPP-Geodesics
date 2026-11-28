/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_RecordCost

/-! # Every retained record entry meets the inspected nominal window

This includes the two
possibly cropped boundary occurrences, with their genuine edges.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.P1

theorem roadRecord_entry_geometry (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (e : RoadEntry) (he : e ∈ (roadRecord R a b hab.le).2) :
    grid.Adj e.1.1 e.1.2 ∧ ∃ u : ℝ, a ≤ R.1.2 u ∧ R.1.2 u ≤ b ∧
      ∃ t : unitInterval, walkPoint R u = (1-(t : ℝ)) • toPlane e.1.1+(t : ℝ) • toPlane e.1.2 := by
  rw [roadRecord_list R hab] at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  have hp := occurrence_positive R (cutParameter_lt_lastParameter R hab) k (List.mem_range.mp hk)
  let l := cutParameter R a
  let v := lastParameter R b
  let i := occurrenceIndex (R,l,v) k
  let u := occurrenceLeft (R,l,v) k
  have hui : (i : ℝ) ≤ u := le_max_right _ _
  have hul : l ≤ u := le_max_left _ _
  have huv : u < v := hp.trans_le (min_le_left _ _)
  have hui' : u < (i : ℝ)+1 := hp.trans_le (min_le_right _ _)
  have hf : ⌊u⌋ = i := Int.floor_eq_iff.mpr ⟨hui,hui'⟩
  refine ⟨R.2.1 _,u,?_,?_,⟨u-i,by constructor <;> linarith only [hui,hui']⟩,?_⟩
  · have h := clock_monotone R hul
    simpa only [l,clock_cutParameter] using h
  · have h := clock_monotone R huv.le
    simpa only [v,clock_lastParameter] using h
  · change walkPoint R u = (1-(u-(i : ℝ))) • toPlane (R.1.1 i)+(u-(i : ℝ)) • toPlane (R.1.1 (i+1))
    rw [walkPoint,hf]

end AhlbergHoffman.Strict.R415.P1
