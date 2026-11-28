/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.FiniteWall
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic

/-! # Ordered first meetings with actual vertical walls

The argument applies to finite lattice
walks with repeated vertices and to self-intersecting tracked walls.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

theorem tracked_wall_coordinate_bound (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n col offset ρ : ℝ) (W : ParametrizedWalk)
    (hW : TrackedWall frame n col offset ρ W) (j : ℤ) :
    |frame ((1/n) • toPlane (W.1.1 j)) 0-col| ≤ ρ := by
  have hh := (norm_le_pi_norm (frame ((1/n) • walkPoint W j-
    (col • frame.symm (Pi.single 0 1)+offset • frame.symm (Pi.single 1 1)+
      W.1.2 j • frame.symm (Pi.single 1 1)))) 0).trans (hW j)
  simpa only [P1.walkPoint_int,map_sub,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_eq_mul,mul_one,mul_zero,add_zero,Real.norm_eq_abs] using hh

theorem exists_wall_meeting_index (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (col offset ρ : ℝ) (W : ParametrizedWalk)
    (hW : TrackedWall frame n col offset ρ W)
    {p q : ℤ × ℤ} (P : grid.Walk p q)
    (hp : frame ((1/n) • toPlane p) 0 < col-ρ)
    (hq : col+ρ < frame ((1/n) • toPlane q) 0) :
    ∃ k : ℕ, k ≤ P.length ∧ ∃ j : ℤ, P.getVert k = W.1.1 j := by
  obtain ⟨z,hz,j,hj⟩ := exists_mem_support_of_tracked_wall frame n hn col offset ρ W hW P hp hq
  obtain ⟨k,hk,hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  exact ⟨k,hk',j,hk.trans hj⟩

/-- First meeting occurrences are strictly ordered. In particular, visiting
a later wall and then returning cannot invalidate the chosen earlier cut. -/
theorem ordered_wall_meetings (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (ρ : ℝ) {m : ℕ}
    (col offset : Fin m → ℝ) (W : Fin m → ParametrizedWalk)
    (hW : ∀ i, TrackedWall frame n (col i) (offset i) ρ (W i))
    (hsep : ∀ i j, i < j → col i+2*ρ < col j)
    {p q : ℤ × ℤ} (P : grid.Walk p q)
    (hp : ∀ i, frame ((1/n) • toPlane p) 0 < col i-ρ)
    (hq : ∀ i, col i+ρ < frame ((1/n) • toPlane q) 0) :
    ∃ k : Fin m → ℕ, StrictMono k ∧
      (∀ i, k i ≤ P.length ∧ ∃ j : ℤ, P.getVert (k i) = (W i).1.1 j) ∧
      (∀ i l, l < k i → ∀ j : ℤ, P.getVert l ≠ (W i).1.1 j) := by
  classical
  have hex i := exists_wall_meeting_index frame n hn (col i) (offset i) ρ (W i) (hW i) P (hp i) (hq i)
  let k := fun i => Nat.find (hex i)
  have hspec i : k i ≤ P.length ∧ ∃ j : ℤ, P.getVert (k i) = (W i).1.1 j := Nat.find_spec (hex i)
  have hfirst i l (hl : l < k i) : ∀ j : ℤ, P.getVert l ≠ (W i).1.1 j := by
    intro j hj
    exact Nat.find_min (hex i) hl ⟨hl.le.trans (hspec i).1,j,hj⟩
  refine ⟨k,?_,hspec,hfirst⟩
  intro i j hij
  obtain ⟨r,hr⟩ := (hspec j).2
  have hb := (abs_le.mp (tracked_wall_coordinate_bound frame n (col j) (offset j) ρ (W j) (hW j) r)).1
  have hend : col i+ρ < frame ((1/n) • toPlane (P.getVert (k j))) 0 := by
    rw [hr]
    linarith only [hb,hsep i j hij]
  obtain ⟨l,hl,s,hs⟩ := exists_wall_meeting_index frame n hn (col i) (offset i) ρ (W i)
    (hW i) (P.take (k j)) (hp i) hend
  have hlk : l ≤ k j := by rw [Walk.take_length] at hl; exact hl.trans (min_le_left _ _)
  rw [Walk.take_getVert,min_eq_right hlk] at hs
  have hil : k i ≤ l := Nat.find_min' (hex i) ⟨hlk.trans (hspec j).1,s,hs⟩
  have hne : l ≠ k j := by
    intro heq
    rw [heq] at hs
    have hi := (abs_le.mp (tracked_wall_coordinate_bound frame n (col i) (offset i) ρ (W i) (hW i) s)).2
    rw [← hs] at hi
    linarith only [hi,hend]
  exact hil.trans_lt (lt_of_le_of_ne hlk hne)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
