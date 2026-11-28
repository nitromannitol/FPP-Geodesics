/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Measure

/-!
# The successor on level points

For a level point on which the translated profile law holds for the step `z = step i`, the
translated successor of the reference state of `(p, i)` is the reference state of
`(markedShift z p, j)`, where `j` is the edge through which the successor leaves its cell.  The
level points leaving through `i` and `j` correspond, under the marked shift, to the level points
whose predecessor edge is `i`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The edge through which the successor of `(p, i)` leaves its cell. -/
noncomputable def succIdx (B : Config → ℝ → Cocycle) (i : Fin 4) (p : LevelBase) : Fin 4 :=
  (succData (Profile B p.1 p.2.1) p.2.2 (0, i)).2

/-- Outgoing at `i`, with successor edge `j`. -/
def EdgeSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) (i j : Fin 4) : Set LevelBase :=
  {p | p ∈ OutSet L B i ∧ succIdx B i p = j}

/-- Outgoing at `j`, with predecessor edge `i`. -/
def PredSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) (i j : Fin 4) : Set LevelBase :=
  {p | p ∈ OutSet L B j ∧ (predData (Profile B p.1 p.2.1) p.2.2 (0, j)).2 = i}

theorem fin4_add_two_eq {k i : Fin 4} (h : k + 2 = i) : k = i + 2 := by
  revert k i; decide

theorem step_add_step_add_two (i : Fin 4) : step i + step (i + 2) = 0 := by
  rw [step_add_two, add_neg_cancel]

/-- A level point with the translated profile law, regular and outgoing at the cell `z`, is sent
by the marked shift to an outgoing level point. -/
theorem markedShift_mem_outSet {z : Vertex} {p : LevelBase} {j : Fin 4}
    (h : TransAt L B z p.1 p.2.1) (hreg : ∀ x, Profile B p.1 p.2.1 x ≠ p.2.2)
    (ho : IsOutgoing (Profile B p.1 p.2.1) p.2.2 z j) :
    markedShift L B z p ∈ OutSet L B j := by
  have hφ := strictMono_affinePhase (a := Profile B p.1 p.2.1 z) h.1
  refine ⟨⟨h.2.1, h.2.2.1⟩, ?_, ?_⟩
  · intro x hx
    change Profile B (latticeShift z p.1) (rParam L B p.1 z p.2.1) x =
      (p.2.2 - Profile B p.1 p.2.1 z) / mShift B p.1 z p.2.1 at hx
    rw [h.2.2.2 x] at hx
    exact hreg (x + z) (by have := (div_left_inj' h.1.ne').1 hx; linarith)
  · have := (isOutgoing_cov hφ z h.2.2.2 rfl 0 j).2 (by rwa [zero_add])
    exact this

/-- Regularity transfers back along the translated profile law. -/
theorem reg_of_shifted {z : Vertex} {p : LevelBase}
    (h : TransAt L B z p.1 p.2.1)
    (hreg : ∀ x, Profile B (markedShift L B z p).1 (markedShift L B z p).2.1 x ≠
        (markedShift L B z p).2.2) :
    ∀ x, Profile B p.1 p.2.1 x ≠ p.2.2 := by
  intro y hy
  apply hreg (y - z)
  change Profile B (latticeShift z p.1) (rParam L B p.1 z p.2.1) (y - z) =
    (p.2.2 - Profile B p.1 p.2.1 z) / mShift B p.1 z p.2.1
  rw [h.2.2.2 (y - z), sub_add_cancel, hy]

theorem coord_injective : Function.Injective (coord : CrossingState L B → Coord) := by
  intro ξ ζ h
  simp only [coord, Prod.mk.injEq] at h
  exact ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem succData_zero_fst (f : Vertex → ℝ) (s : ℝ) (i : Fin 4) :
    (succData f s (0, i)).1 = step i := by
  simp [succData]

theorem translatedSuccessor_stateOf {i : Fin 4} {p : OutSet L B i}
    (h : TransAt L B (step i) p.1.1 p.1.2.1) :
    ∃ hm : markedShift L B (step i) p.1 ∈ OutSet L B (succIdx B i p.1),
      translatedSuccessor L B (stateOf i p) = stateOf (succIdx B i p.1) ⟨markedShift L B (step i) p.1, hm⟩ := by
  have hreg := p.2.2.1
  have hs := isOutgoing_succData hreg p.2.2.2
  rw [succData_zero_fst] at hs
  have hm : markedShift L B (step i) p.1 ∈ OutSet L B (succIdx B i p.1) :=
    markedShift_mem_outSet h hreg hs
  refine ⟨hm, coord_injective ?_⟩
  rw [coord_translatedSuccessor]
  have hT : TransAt L B (succData (Profile B p.1.1 p.1.2.1) p.1.2.2 (0, i)).1 p.1.1 p.1.2.1 := by
    rw [succData_zero_fst]; exact h
  simp only [succMap, shiftPair, shiftCoord, coord_stateOf, hT, ite_true]
  rw [succData_zero_fst]
  rfl

theorem succData_zero_eq (f : Vertex → ℝ) (s : ℝ) (i : Fin 4) :
    succData f s (0, i) = (step i, (succData f s (0, i)).2) :=
  Prod.ext (succData_zero_fst f s i) rfl

/-- The marked shift sends the level points leaving through `i` and `j` to the level points
leaving through `j` whose predecessor edge is `i`. -/
theorem markedShift_mem_predSet {i : Fin 4} {p : LevelBase} (hp : p ∈ OutSet L B i)
    (h : TransAt L B (step i) p.1 p.2.1) :
    markedShift L B (step i) p ∈ PredSet L B i (succIdx B i p) := by
  have hreg := hp.2.1
  have hout := hp.2.2
  have hu := isOutgoing_succData hreg hout
  rw [succData_zero_fst] at hu
  have hφ := strictMono_affinePhase (a := Profile B p.1 p.2.1 (step i)) h.1
  refine ⟨markedShift_mem_outSet h hreg hu, ?_⟩
  have hc := predData_cov (s := p.2.2)
    (s' := (p.2.2 - Profile B p.1 p.2.1 (step i)) / mShift B p.1 (step i) p.2.1)
    hφ (step i) h.2.2.2 rfl 0 (succIdx B i p)
  have hps := predData_succData hreg hout
  rw [succData_zero_eq] at hps
  change (predData (Profile B (latticeShift (step i) p.1) (rParam L B p.1 (step i) p.2.1))
    ((p.2.2 - Profile B p.1 p.2.1 (step i)) / mShift B p.1 (step i) p.2.1) (0, succIdx B i p)).2 = i
  rw [hc]
  simp only [zero_add]
  rw [show (succIdx B i p) = (succData (Profile B p.1 p.2.1) p.2.2 (0, i)).2 from rfl, hps]

theorem mem_edgeSet_of_markedShift {i j : Fin 4} {p : LevelBase} (hw' : p ∈ levelWindow L)
    (h : TransAt L B (step i) p.1 p.2.1) (hF : markedShift L B (step i) p ∈ PredSet L B i j) :
    p ∈ EdgeSet L B i j := by
  have hφ := strictMono_affinePhase (a := Profile B p.1 p.2.1 (step i)) h.1
  obtain ⟨⟨_, hreg', hout'⟩, hpred⟩ := hF
  have hreg := reg_of_shifted h hreg'
  have ho := (isOutgoing_cov hφ (step i) h.2.2.2 rfl 0 j).1 hout'
  rw [zero_add] at ho
  have hc := predData_cov (s := p.2.2)
    (s' := (p.2.2 - Profile B p.1 p.2.1 (step i)) / mShift B p.1 (step i) p.2.1)
    hφ (step i) h.2.2.2 rfl 0 j
  change (predData (Profile B (latticeShift (step i) p.1) (rParam L B p.1 (step i) p.2.1))
    ((p.2.2 - Profile B p.1 p.2.1 (step i)) / mShift B p.1 (step i) p.2.1) (0, j)).2 = i at hpred
  rw [hc] at hpred
  simp only [zero_add] at hpred
  set f := Profile B p.1 p.2.1
  have hk : predEdge f p.2.2 (step i) j + 2 = i := hpred
  have hk' := fin4_add_two_eq hk
  have hw : predData f p.2.2 (step i, j) = (0, i) :=
    Prod.ext (by
      show step i + step (predEdge f p.2.2 (step i) j) = 0
      rw [hk', step_add_step_add_two]) hpred
  have hwo := isOutgoing_predData hreg ho
  rw [hw] at hwo
  have hs := succData_predData hreg ho
  rw [hw] at hs
  exact ⟨⟨hw', hreg, hwo⟩, congrArg Prod.snd hs⟩

end AhlbergHoffman.A2.PartB.CornerFlux
