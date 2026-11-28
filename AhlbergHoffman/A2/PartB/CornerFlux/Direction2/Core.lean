/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Assembly

/-!
# One crossing state forces `K ⊆ {θ, -θ}`, from the lattice separation premise
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

theorem iterate_succ_data {L : Config → ℝ} {B : Config → ℝ → Cocycle} (k : ℕ)
    (ξ : CrossingState L B) :
    ((crossingSuccessor L B)^[k] ξ).s = ξ.s ∧ ((crossingSuccessor L B)^[k] ξ).ω = ξ.ω ∧
      ((crossingSuccessor L B)^[k] ξ).t = ξ.t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

theorem iterate_pred_data {L : Config → ℝ} {B : Config → ℝ → Cocycle} (k : ℕ)
    (ξ : CrossingState L B) :
    ((crossingPredecessor L B)^[k] ξ).s = ξ.s ∧ ((crossingPredecessor L B)^[k] ξ).ω = ξ.ω ∧
      ((crossingPredecessor L B)^[k] ξ).t = ξ.t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

theorem orbit_data {L : Config → ℝ} {B : Config → ℝ → Cocycle} (ξ ζ : CrossingState L B) {k : ℕ}
    (hζ : ζ = (crossingSuccessor L B)^[k] ξ ∨ ζ = (crossingPredecessor L B)^[k] ξ) :
    ζ.s = ξ.s ∧ ζ.ω = ξ.ω ∧ ζ.t = ξ.t := by
  rcases hζ with rfl | rfl
  · exact iterate_succ_data k ξ
  · exact iterate_pred_data k ξ

/-- An edge with both ends strictly above the level is crossed by no state of the orbit. -/
theorem not_orbitCrosses_of_above {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) {u v : Vertex} (hu : ξ.s < Profile B ξ.ω ξ.t u)
    (hv : ξ.s < Profile B ξ.ω ξ.t v) : ¬ OrbitCrosses L B ξ (u, v) := by
  rintro ⟨k, ζ, hζ, h⟩
  obtain ⟨h1, h2, h3⟩ := orbit_data ξ ζ hζ
  have hout := ζ.outgoing
  rw [h2, h3, h1] at hout
  rcases h with h | h
  · obtain ⟨ha, hb⟩ := Prod.mk.inj (h : (Contour.corner ζ.q ζ.i, Contour.corner ζ.q (ζ.i + 1)) = (u, v))
    rw [← hb] at hv; linarith [hout.2]
  · obtain ⟨ha, hb⟩ : Contour.corner ζ.q ζ.i = v ∧ Contour.corner ζ.q (ζ.i + 1) = u :=
      Prod.mk.inj (h : (Contour.corner ζ.q ζ.i, Contour.corner ζ.q (ζ.i + 1)) = (v, u))
    rw [← hb] at hu; linarith [hout.2]

/-- An edge with both ends strictly below the level is crossed by no state of the orbit. -/
theorem not_orbitCrosses_of_below {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) {u v : Vertex} (hu : Profile B ξ.ω ξ.t u < ξ.s)
    (hv : Profile B ξ.ω ξ.t v < ξ.s) : ¬ OrbitCrosses L B ξ (u, v) := by
  rintro ⟨k, ζ, hζ, h⟩
  obtain ⟨h1, h2, h3⟩ := orbit_data ξ ζ hζ
  have hout := ζ.outgoing
  rw [h2, h3, h1] at hout
  rcases h with h | h
  · obtain ⟨ha, hb⟩ := Prod.mk.inj (h : (Contour.corner ζ.q ζ.i, Contour.corner ζ.q (ζ.i + 1)) = (u, v))
    rw [← ha] at hu; linarith [hout.1]
  · obtain ⟨ha, hb⟩ : Contour.corner ζ.q ζ.i = v ∧ Contour.corner ζ.q (ζ.i + 1) = u :=
      Prod.mk.inj (h : (Contour.corner ζ.q ζ.i, Contour.corner ζ.q (ζ.i + 1)) = (v, u))
    rw [← ha] at hv; linarith [hout.1]

end AhlbergHoffman.A2.PartB.CornerFlux
