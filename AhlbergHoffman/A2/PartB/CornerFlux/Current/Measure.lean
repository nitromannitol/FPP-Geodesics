/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Meas

/-!
# The current measure

`currentMeasure P L B` is the level measure integrated against the directed occurrences leaving the
reference cell: on the level points where the edge `i` of the reference cell is an outgoing
occurrence of a regular level, the state with that edge.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The level points at which the edge `i` of the reference cell is an outgoing occurrence. -/
def OutSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) (i : Fin 4) : Set LevelBase :=
  {p | p ∈ levelWindow L ∧ (∀ x, Profile B p.1 p.2.1 x ≠ p.2.2) ∧
    IsOutgoing (Profile B p.1 p.2.1) p.2.2 0 i}

/-- The reference state of an outgoing level point. -/
def stateOf (i : Fin 4) (p : OutSet L B i) : CrossingState L B where
  ω := p.1.1
  t := p.1.2.1
  s := p.1.2.2
  q := 0
  i := i
  time_window := p.2.1
  regular := fun ⟨x, hx⟩ => p.2.2.1 x hx
  outgoing := p.2.2.2

theorem coord_stateOf (i : Fin 4) (p : OutSet L B i) :
    coord (stateOf i p) = (p.1.1, p.1.2.1, p.1.2.2, 0, i) := rfl

theorem measurableSet_outSet
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) (i : Fin 4) : MeasurableSet (OutSet L B i) := by
  have hbase : Measurable (fun p : LevelBase => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprof : ∀ x, Measurable (fun p : LevelBase => Profile B p.1 p.2.1 x) := fun x =>
    (hd 0 x).comp hbase
  have hs : Measurable (fun p : LevelBase => p.2.2) := measurable_snd.comp measurable_snd
  unfold OutSet IsOutgoing
  simp only [ofPred_and, ofPred_forall]
  refine (Marked.measurableSet_levelWindow hL).inter
    ((MeasurableSet.iInter fun x => ?_).inter
      ((measurableSet_lt hs (hprof _)).inter (measurableSet_lt (hprof _) hs)))
  exact (measurableSet_eq_fun (hprof x) hs).compl

theorem measurable_stateOf (i : Fin 4) : Measurable (stateOf (L := L) (B := B) i) := by
  apply measurable_comap_iff.2
  show Measurable (fun p : OutSet L B i => coord (stateOf i p))
  simp only [coord_stateOf]
  exact (measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
        (measurable_const.prodMk measurable_const)))

/-- The level points whose reference state lies in `A`. -/
def pull (i : Fin 4) (A : Set (CrossingState L B)) : Set LevelBase :=
  Subtype.val '' (stateOf i ⁻¹' A)

theorem mem_pull {i : Fin 4} {A : Set (CrossingState L B)} {p : LevelBase} :
    p ∈ pull i A ↔ ∃ h : p ∈ OutSet L B i, stateOf i ⟨p, h⟩ ∈ A := by
  simp [pull]

theorem pull_subset (i : Fin 4) (A : Set (CrossingState L B)) : pull i A ⊆ OutSet L B i := by
  rintro p hp
  obtain ⟨h, _⟩ := mem_pull.1 hp
  exact h

/-- The current: the level measure integrated against the outgoing occurrences of the reference
cell. -/
noncomputable def currentMeasure (P : Measure Config) (L : Config → ℝ)
    (B : Config → ℝ → Cocycle) : Measure (CrossingState L B) :=
  ∑ i : Fin 4, ((levelMeasure P L).comap (Subtype.val : OutSet L B i → LevelBase)).map
    (stateOf i)

theorem measurableSet_pull
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) (i : Fin 4) {A : Set (CrossingState L B)} (hA : MeasurableSet A) :
    MeasurableSet (pull i A) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_outSet hd hL i)).measurableSet_image'
    (measurable_stateOf i hA)

theorem currentMeasure_apply (P : Measure Config)
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) {A : Set (CrossingState L B)} (hA : MeasurableSet A) :
    currentMeasure P L B A = ∑ i : Fin 4, levelMeasure P L (pull i A) := by
  unfold currentMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_stateOf i) hA,
    (MeasurableEmbedding.subtype_coe (measurableSet_outSet hd hL i)).comap_apply]
  rfl

end AhlbergHoffman.A2.PartB.CornerFlux
