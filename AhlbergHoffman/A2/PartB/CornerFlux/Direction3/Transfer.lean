/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3.Orbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3.Set
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Defs

/-!
# Transfer of the orbit velocity from the translated maps to the crossing maps

For a state `ξ` of the invariant orbit-good set, the displacement sequences along the translated
orbit and along the crossing orbit coincide.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem displacement_succ_corr {ξ : CrossingState L B} (hq : ξ.q = 0)
    (hG : ∀ n, TransAt L B (crossingSuccessor L B ((translatedSuccessor L B)^[n] ξ)).q
      ((translatedSuccessor L B)^[n] ξ).ω ((translatedSuccessor L B)^[n] ξ).t) (n : ℕ) :
    crossingDisplacement L B ((translatedSuccessor L B)^[n] ξ) =
      crossingDisplacement L B ((crossingSuccessor L B)^[n] ξ) :=
  crossingDisplacement_cov (orbit_edge_corr (crossingSuccessor L B) (translatedSuccessor L B)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingSuccessor L B ζ).outgoing)
    crossingSuccessor_cov (fun _ h => translatedSuccessor_of h) ξ hq hG n).2.1

theorem displacement_pred_corr {ξ : CrossingState L B} (hq : ξ.q = 0)
    (hG : ∀ n, TransAt L B (crossingPredecessor L B ((translatedPredecessor L B)^[n] ξ)).q
      ((translatedPredecessor L B)^[n] ξ).ω ((translatedPredecessor L B)^[n] ξ).t) (n : ℕ) :
    crossingDisplacement L B ((translatedPredecessor L B)^[n] ξ) =
      crossingDisplacement L B ((crossingPredecessor L B)^[n] ξ) :=
  crossingDisplacement_cov (orbit_edge_corr (crossingPredecessor L B) (translatedPredecessor L B)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingPredecessor L B ζ).outgoing)
    crossingPredecessor_cov (fun _ h => translatedPredecessor_of h) ξ hq hG n).2.1

/-- The velocity of the translated maps is the velocity of the crossing maps. -/
theorem orbitVelocity_transfer {X' : Set (CrossingState L B)} {X : Set (CrossingState L B)}
    (hX'X : X' ⊆ X) (hXq : ∀ ξ ∈ X, ξ.q = 0)
    (hSX : MapsTo (translatedSuccessor L B) X X) (hRX : MapsTo (translatedPredecessor L B) X X)
    (hS' : MapsTo (translatedSuccessor L B) X' X') (hR' : MapsTo (translatedPredecessor L B) X' X')
    (hgood : ∀ ξ ∈ X', GoodAt ξ)
    [DecidablePred (· ∈ X')] (V : CrossingState L B → Plane) {ξ : CrossingState L B} (hξ : ξ ∈ X')
    (h : OrbitVelocity (X'.piecewise (translatedSuccessor L B) id)
      (X'.piecewise (translatedPredecessor L B) id) (crossingDisplacement L B) V ξ) :
    OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B) (crossingDisplacement L B)
      V ξ := by
  have hit1 : ∀ n, (X'.piecewise (translatedSuccessor L B) id)^[n] ξ =
      (translatedSuccessor L B)^[n] ξ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        piecewise_eq_of_mem _ _ _ (hS'.iterate n hξ)]
  have hit2 : ∀ n, (X'.piecewise (translatedPredecessor L B) id)^[n] ξ =
      (translatedPredecessor L B)^[n] ξ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        piecewise_eq_of_mem _ _ _ (hR'.iterate n hξ)]
  have hq := hXq ξ (hX'X hξ)
  have hGs : ∀ n, TransAt L B (crossingSuccessor L B ((translatedSuccessor L B)^[n] ξ)).q
      ((translatedSuccessor L B)^[n] ξ).ω ((translatedSuccessor L B)^[n] ξ).t := fun n =>
    hgood _ (hS'.iterate n hξ) _ (toPlane_successor_q_mem
      (hXq _ ((hSX.iterate n) (hX'X hξ))))
  have hGp : ∀ n, TransAt L B (crossingPredecessor L B ((translatedPredecessor L B)^[n] ξ)).q
      ((translatedPredecessor L B)^[n] ξ).ω ((translatedPredecessor L B)^[n] ξ).t := fun n =>
    hgood _ (hR'.iterate n hξ) _ (toPlane_predecessor_q_mem
      (hXq _ ((hRX.iterate n) (hX'X hξ))))
  refine ⟨?_, ?_⟩
  · have := h.1
    simp only [hit1, displacement_succ_corr hq hGs] at this
    exact this
  · have := h.2
    simp only [hit2, displacement_pred_corr hq hGp] at this
    exact this

end AhlbergHoffman.A2.PartB.CornerFlux
