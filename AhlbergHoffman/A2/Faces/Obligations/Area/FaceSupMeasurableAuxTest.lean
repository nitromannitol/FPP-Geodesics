/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events

/-!
# The counterclockwise order test is measurable (auxiliary for `measurable_faceSup`)

Part II, Section 5.1. For a fixed finite list `l` of indices and measurable representatives
`ω ↦ H i ω 0`, the set of environments for which the representatives of `l` form a counterclockwise list of
distinct ends is a finite conjunction of the measurable sets `{Coalesce}` and `{EndsCCW}`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- For a fixed finite list of indices the set of environments for which the representatives of the list
form a counterclockwise list of distinct ends is measurable. -/
theorem faceSupMeas_measurableSet_isCCWEndList {α ι : Type*} [MeasurableSpace α]
    (H : ι → α → ℕ → ℤ × ℤ) (hH : ∀ i, Measurable (H i)) (l : List ι) :
    MeasurableSet {ω : α | IsCCWEndList (l.map fun i => H i ω)} := by
  simp only [IsCCWEndList, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [List.pairwise_map]
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.pairwise_cons, Set.ofPred_and]
      refine MeasurableSet.inter ?_ ih
      have : {ω : α | ∀ b ∈ l, ¬ Coalesce (H a ω) (H b ω)} =
          ⋂ b ∈ {b | b ∈ l}, {ω | ¬ Coalesce (H a ω) (H b ω)} := by
        ext ω
        simp
      rw [this]
      exact MeasurableSet.biInter l.finite_toSet.countable fun b _ =>
        (PartB.Transfer.measurableSet_coalesce (hH a) (hH b)).compl
  · simp only [List.length_map, List.getElem_map, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun hij =>
        MeasurableSet.iInter fun hjk => MeasurableSet.iInter fun hk => ?_
    exact PartB.Transfer.measurableSet_endsCCW (hH l[i]) (hH l[j]) (hH l[k])

end AhlbergHoffman.A2.Faces
