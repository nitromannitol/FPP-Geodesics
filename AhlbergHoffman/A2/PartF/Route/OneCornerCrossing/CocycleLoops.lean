/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CocycleOrbit
public import AhlbergHoffman.A2.PartE.Route.OrbitLine

/-!
# Escaping phase rays exclude periodic crossings

A periodic contour produces a closed dual walk. Its
crossed edges run from the high phase to the low phase, so neither phase ray
crosses the walk. The finite-walk winding contradiction is `PartE.orbitLoop_false`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace OneCornerCrossingAux

theorem prev_iterate_next_iterate {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ) (d : ℕ) :
    (crossPrev A)^[d] ((crossNext A)^[d] ξ) = ξ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply' (crossNext A),
      Function.iterate_succ_apply (crossPrev A),
      prev_next (next_iterate_structure hξ d).1]
    exact ih

end OneCornerCrossingAux

theorem Route.F140 : Stmt.F140 := by
  intro A ξ hξ gh gl hgh0 hgl0 hgh hgl hghp hglp d hd hper
  have hprev : (crossPrev A)^[d] ξ = ξ := by
    have h := OneCornerCrossingAux.prev_iterate_next_iterate hξ d
    rwa [hper] at h
  let ζ : ℕ → State := fun j => (crossPrev A)^[j] ξ
  let f : ℕ → Vertex := fun j => (ζ j).q
  let ι : ℕ → Fin 4 := fun j => (ζ j).i
  have hstep : ∀ j, f (j + 1) = f j + step (ι j) := by
    intro j
    change ((crossPrev A)^[j + 1] ξ).q = _
    rw [Function.iterate_succ_apply']
    rfl
  have hperf : f d = f 0 := congrArg State.q hprev
  have hphase : ∀ j, ξ.s < A ξ.ω (PartE.orbitLoopEdge f ι j).1 ∧
      A ξ.ω (PartE.orbitLoopEdge f ι j).2 < ξ.s := by
    intro j
    have h := OneCornerCrossingAux.prev_iterate_structure hξ j
    have ho := h.1.2
    change ξ.s < A ξ.ω (corner (ζ j).q (ζ j).i) ∧
      A ξ.ω (corner (ζ j).q ((ζ j).i + 1)) < ξ.s
    change (ζ j).s < A (ζ j).ω (corner (ζ j).q (ζ j).i) ∧
      A (ζ j).ω (corner (ζ j).q ((ζ j).i + 1)) < (ζ j).s at ho
    rwa [h.2.1, h.2.2] at ho
  refine PartE.orbitLoop_false (f := f) (ι := ι) hd hstep hperf
    (gh := gh) (gl := gl) ?_ hgh0 hgl0 hgh.injective hgl.injective hgh.adj hgl.adj ?_ ?_
  · intro j _ he
    have h := congrArg Prod.fst he
    have hh := (hphase j).1
    rw [h] at hh
    exact (lt_trans (hphase 0).2 hh).false
  · intro k j _
    constructor
    · intro he
      have h := congrArg Prod.snd he
      have hh := (hphase j).2
      rw [h] at hh
      exact (lt_trans hh (hghp (k + 1))).false
    · intro he
      have h := congrArg Prod.snd he
      have hh := (hphase j).2
      rw [h] at hh
      exact (lt_trans hh (hghp k)).false
  · intro k j _
    constructor
    · intro he
      have h := congrArg Prod.fst he
      have hh := (hphase j).1
      rw [h] at hh
      exact (lt_trans (hglp k) hh).false
    · intro he
      have h := congrArg Prod.fst he
      have hh := (hphase j).1
      rw [h] at hh
      exact (lt_trans (hglp (k + 1)) hh).false

end AhlbergHoffman.A2.PartF
