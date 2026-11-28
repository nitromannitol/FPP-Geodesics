/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Maps

/-!
# Measurability of the translated successor and predecessor
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

/-- The coordinates of a crossing state. -/
abbrev Coord := Config × ℝ × ℝ × Vertex × Fin 4

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

open Classical in
/-- Move the cell `z` to the reference cell and set the edge to `j`, when the translated profile law
holds; otherwise do nothing. -/
noncomputable def shiftCoord (L : Config → ℝ) (B : Config → ℝ → Cocycle) (z : Vertex) (j : Fin 4)
    (c : Coord) : Coord :=
  if TransAt L B z c.1 c.2.1 then
    (latticeShift z c.1, rParam L B c.1 z c.2.1,
      (c.2.2.1 - Profile B c.1 c.2.1 z) / mShift B c.1 z c.2.1, 0, j)
  else c

/-- `shiftCoord` with the target cell and edge as an argument. -/
noncomputable def shiftPair (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (a : Coord × (Vertex × Fin 4)) : Coord :=
  shiftCoord L B a.2.1 a.2.2 a.1

/-- The successor map on coordinates. -/
noncomputable def succMap (L : Config → ℝ) (B : Config → ℝ → Cocycle) (c : Coord) : Coord :=
  shiftPair L B (c, succData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2))

/-- The predecessor map on coordinates. -/
noncomputable def predMap (L : Config → ℝ) (B : Config → ℝ → Cocycle) (c : Coord) : Coord :=
  shiftPair L B (c, predData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2))

theorem coord_translatedSuccessor (ξ : CrossingState L B) :
    coord (translatedSuccessor L B ξ) = succMap L B (coord ξ) := by
  by_cases h : TransAt L B (crossingSuccessor L B ξ).q ξ.ω ξ.t
  · have h' : TransAt L B (succData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1 ξ.ω ξ.t := h
    rw [translatedSuccessor_of h]
    simp only [succMap, shiftPair, shiftCoord, coord, h', ite_true]
    rfl
  · have h' : ¬ TransAt L B (succData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1 ξ.ω ξ.t := h
    rw [translatedSuccessor_of_not h]
    simp only [succMap, shiftPair, shiftCoord, coord, h', ite_false]

theorem coord_translatedPredecessor (ξ : CrossingState L B) :
    coord (translatedPredecessor L B ξ) = predMap L B (coord ξ) := by
  by_cases h : TransAt L B (crossingPredecessor L B ξ).q ξ.ω ξ.t
  · have h' : TransAt L B (predData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1 ξ.ω ξ.t := h
    rw [translatedPredecessor_of h]
    simp only [predMap, shiftPair, shiftCoord, coord, h', ite_true]
    rfl
  · have h' : ¬ TransAt L B (predData (Profile B ξ.ω ξ.t) ξ.s (ξ.q, ξ.i)).1 ξ.ω ξ.t := h
    rw [translatedPredecessor_of_not h]
    simp only [predMap, shiftPair, shiftCoord, coord, h', ite_false]

section Measurability

variable (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
  (hL : Measurable L)
include hd hL

theorem measurable_shiftCoord (z : Vertex) (j : Fin 4) : Measurable (shiftCoord L B z j) := by
  have hbase : Measurable (fun c : Coord => (c.1, c.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hset : MeasurableSet {c : Coord | TransAt L B z c.1 c.2.1} :=
    (measurableSet_transAt hd hL z).preimage hbase
  have hθ : Measurable (fun c : Coord => latticeShift z c.1) :=
    (measurable_latticeShift z).comp measurable_fst
  have hr : Measurable (fun c : Coord => rParam L B c.1 z c.2.1) :=
    (Marked.measurable_rParam hd L z).comp hbase
  have hm : Measurable (fun c : Coord => mShift B c.1 z c.2.1) :=
    (Marked.measurable_mShift hd z).comp hbase
  have ha : Measurable (fun c : Coord => Profile B c.1 c.2.1 z) :=
    (Marked.measurable_profile hd z).comp hbase
  have hs : Measurable (fun c : Coord => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  unfold shiftCoord
  refine Measurable.ite hset ?_ measurable_id
  exact hθ.prodMk (hr.prodMk (((hs.sub ha).div hm).prodMk (measurable_const.prodMk measurable_const)))

theorem measurable_shiftPair : Measurable (shiftPair L B) := by
  apply measurable_from_prod_countable_left
  rintro ⟨z, j⟩
  exact measurable_shiftCoord hd hL z j

theorem measurable_succMap : Measurable (succMap L B) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile B p.1 p.2 x) := fun x => hd 0 x
  have hu : Measurable (fun c : Coord =>
      succData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := measurable_succTuple hB
  exact (measurable_shiftPair hd hL).comp (measurable_id.prodMk hu)

theorem measurable_predMap : Measurable (predMap L B) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile B p.1 p.2 x) := fun x => hd 0 x
  have hu : Measurable (fun c : Coord =>
      predData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := measurable_predTuple hB
  exact (measurable_shiftPair hd hL).comp (measurable_id.prodMk hu)

theorem measurable_translatedSuccessor : Measurable (translatedSuccessor L B) := by
  apply measurable_comap_iff.2
  have : (coord : CrossingState L B → Coord) ∘ translatedSuccessor L B =
      succMap L B ∘ coord := funext coord_translatedSuccessor
  show Measurable (coord ∘ translatedSuccessor L B)
  rw [this]
  exact (measurable_succMap hd hL).comp coord_measurable

theorem measurable_translatedPredecessor : Measurable (translatedPredecessor L B) := by
  apply measurable_comap_iff.2
  have : (coord : CrossingState L B → Coord) ∘ translatedPredecessor L B =
      predMap L B ∘ coord := funext coord_translatedPredecessor
  show Measurable (coord ∘ translatedPredecessor L B)
  rw [this]
  exact (measurable_predMap hd hL).comp coord_measurable

end Measurability

end AhlbergHoffman.A2.PartB.CornerFlux
