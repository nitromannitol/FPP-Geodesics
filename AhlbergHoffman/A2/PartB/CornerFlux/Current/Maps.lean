/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Trans

/-!
# The successor seen from the reference cell

`crossingSuccessor` keeps `(ω, t, s)` and moves the cell.  The translated successor moves the new
cell back to the reference cell by the marked shift `(ω, t, s) ↦ (θ_z ω, r_z t, (s - a_t(z)) / m_z(t))`
(`TransAt` says the profile transforms accordingly); where this does not apply the map is the
identity.  The translated predecessor is the same for the predecessor.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem isOutgoing_cov {f f' : Vertex → ℝ} {s s' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, f' x = φ (f (x + z))) (hs : s' = φ s) (q : Vertex) (i : Fin 4) :
    IsOutgoing f' s' q i ↔ IsOutgoing f s (q + z) i := by
  have hc : ∀ k, corner (q + z) k = corner q k + z := fun k => by
    simp only [corner]; abel
  simp only [IsOutgoing, hc, hf, hs, hφ.lt_iff_lt]

theorem strictMono_affinePhase {a m : ℝ} (hm : 0 < m) : StrictMono (fun u : ℝ => (u - a) / m) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h a) hm

/-- The state obtained by moving the cell `z` to the reference cell, when the translated profile
law holds. -/
noncomputable def translateState (z : Vertex) (ξ : CrossingState L B) (i : Fin 4)
    (h : TransAt L B z ξ.ω ξ.t) (ho : IsOutgoing (Profile B ξ.ω ξ.t) ξ.s z i) :
    CrossingState L B where
  ω := latticeShift z ξ.ω
  t := rParam L B ξ.ω z ξ.t
  s := (ξ.s - Profile B ξ.ω ξ.t z) / mShift B ξ.ω z ξ.t
  q := 0
  i := i
  time_window := ⟨h.2.1, h.2.2.1⟩
  regular := by
    rintro ⟨x, hx⟩
    rw [h.2.2.2 x] at hx
    exact ξ.hreg (x + z) (by
      have := (div_left_inj' h.1.ne').1 hx
      linarith)
  outgoing := by
    refine (isOutgoing_cov (strictMono_affinePhase (a := Profile B ξ.ω ξ.t z) h.1) z
      h.2.2.2 rfl 0 i).2 ?_
    rwa [zero_add]

open Classical in
/-- The successor with the new cell moved back to the reference cell. -/
noncomputable def translatedSuccessor (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : CrossingState L B :=
  if h : TransAt L B (crossingSuccessor L B ξ).q ξ.ω ξ.t then
    translateState (crossingSuccessor L B ξ).q ξ (crossingSuccessor L B ξ).i h
      (crossingSuccessor L B ξ).outgoing
  else ξ

open Classical in
/-- The predecessor with the previous cell moved back to the reference cell. -/
noncomputable def translatedPredecessor (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ξ : CrossingState L B) : CrossingState L B :=
  if h : TransAt L B (crossingPredecessor L B ξ).q ξ.ω ξ.t then
    translateState (crossingPredecessor L B ξ).q ξ (crossingPredecessor L B ξ).i h
      (crossingPredecessor L B ξ).outgoing
  else ξ

theorem translatedSuccessor_of {ξ : CrossingState L B}
    (h : TransAt L B (crossingSuccessor L B ξ).q ξ.ω ξ.t) :
    translatedSuccessor L B ξ = translateState (crossingSuccessor L B ξ).q ξ
      (crossingSuccessor L B ξ).i h (crossingSuccessor L B ξ).outgoing :=
  dite_eq_left h

theorem translatedPredecessor_of {ξ : CrossingState L B}
    (h : TransAt L B (crossingPredecessor L B ξ).q ξ.ω ξ.t) :
    translatedPredecessor L B ξ = translateState (crossingPredecessor L B ξ).q ξ
      (crossingPredecessor L B ξ).i h (crossingPredecessor L B ξ).outgoing :=
  dite_eq_left h

theorem translatedSuccessor_of_not {ξ : CrossingState L B}
    (h : ¬ TransAt L B (crossingSuccessor L B ξ).q ξ.ω ξ.t) :
    translatedSuccessor L B ξ = ξ :=
  dite_eq_right h

theorem translatedPredecessor_of_not {ξ : CrossingState L B}
    (h : ¬ TransAt L B (crossingPredecessor L B ξ).q ξ.ω ξ.t) :
    translatedPredecessor L B ξ = ξ :=
  dite_eq_right h

end AhlbergHoffman.A2.PartB.CornerFlux
