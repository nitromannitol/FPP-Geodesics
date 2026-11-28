/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Geometry.FrameTracking
public import AhlbergHoffman.Strict.R415.P1.Coding.FiniteWalk
public import AhlbergHoffman.Bridge.Shift
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic.Module

/-! # Extending an arbitrary finite lattice walk by straight tails

The middle walk can have any loops.
Both tails use a single genuine lattice step, so they can be kept
strictly outside a tracked wall's strip.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open P1

def extendedVertex {p q : ℤ × ℤ} (P : grid.Walk p q) (a : ℤ × ℤ) (i : ℤ) : ℤ × ℤ :=
  if i ≤ 0 then p+i • a else if i ≤ (P.length : ℤ) then P.getVert i.toNat
  else q+(i-(P.length : ℤ)) • a

theorem extendedVertex_left {p q : ℤ × ℤ} (P : grid.Walk p q) (a : ℤ × ℤ) (i : ℤ) (hi : i ≤ 0) :
    extendedVertex P a i = p+i • a := by simp only [extendedVertex,hi,ite_true]

theorem extendedVertex_middle {p q : ℤ × ℤ} (P : grid.Walk p q) (a : ℤ × ℤ) (i : ℤ)
    (hi : 0 ≤ i) (hi' : i ≤ (P.length : ℤ)) : extendedVertex P a i = P.getVert i.toNat := by
  by_cases h : i ≤ 0
  · have he : i = 0 := by omega
    subst i
    simp only [extendedVertex,le_refl,ite_true,zero_smul,add_zero,Int.toNat_zero,Walk.getVert_zero]
  · simp only [extendedVertex,h,hi',ite_false,ite_true]

theorem extendedVertex_right {p q : ℤ × ℤ} (P : grid.Walk p q) (a : ℤ × ℤ) (i : ℤ)
    (hi : (P.length : ℤ) < i) : extendedVertex P a i = q+(i-(P.length : ℤ)) • a := by
  have h : ¬ i ≤ 0 := by omega
  simp only [extendedVertex,h,not_le.mpr hi,ite_false]

theorem linear_lattice_adjacent (p a : ℤ × ℤ) (ha : grid.Adj 0 a) (i : ℤ) :
    grid.Adj (p+i • a) (p+(i+1) • a) := by
  have h := (Bridge.shiftIso (p+i • a)).map_rel_iff.mpr ha
  change grid.Adj (0+(p+i • a)) (a+(p+i • a)) at h
  have he : p+(i+1) • a = a+(p+i • a) := by rw [add_zsmul,one_zsmul]; abel
  simpa only [zero_add,he] using h

theorem extendedVertex_adjacent {p q : ℤ × ℤ} (P : grid.Walk p q)
    (a : ℤ × ℤ) (ha : grid.Adj 0 a) (i : ℤ) :
    grid.Adj (extendedVertex P a i) (extendedVertex P a (i+1)) := by
  by_cases hi : i < 0
  · rw [extendedVertex_left P a i hi.le,extendedVertex_left P a (i+1) (by omega)]
    exact linear_lattice_adjacent p a ha i
  have hi0 : 0 ≤ i := le_of_not_gt hi
  rcases lt_trichotomy i (P.length : ℤ) with h | h | h
  · rw [extendedVertex_middle P a i hi0 h.le,
      extendedVertex_middle P a (i+1) (by omega) (by omega)]
    have hs : (i+1).toNat = i.toNat+1 := by omega
    rw [hs]
    exact P.adj_getVert_succ (by omega)
  · subst i
    rw [extendedVertex_middle P a _ (by omega) le_rfl,Int.toNat_natCast,Walk.getVert_length,
      extendedVertex_right P a _ (by omega)]
    simpa only [add_sub_cancel_left,zero_add,one_zsmul,zero_smul,add_zero] using linear_lattice_adjacent q a ha 0
  · rw [extendedVertex_right P a i h,extendedVertex_right P a (i+1) (by omega)]
    simpa only [show i+1-(P.length : ℤ) = (i-(P.length : ℤ))+1 by omega] using
      linear_lattice_adjacent q a ha (i-P.length)

/-- The finite detour changes only the finite tracking constant. -/
theorem extendedVertex_bounded_tracking {p q : ℤ × ℤ} (P : grid.Walk p q) (a : ℤ × ℤ) :
    ∃ C : ℝ, ∀ i : ℤ, ‖toPlane (extendedVertex P a i)-(i : ℝ) • toPlane a‖ ≤ C := by
  let E (k : Fin (P.length+1)) :=
    ‖toPlane (P.getVert k)-(k : ℝ) • toPlane a‖
  obtain ⟨C,hC⟩ := (Set.finite_range E).bddAbove
  let D := max C (max ‖toPlane p‖ ‖toPlane q-(P.length : ℝ) • toPlane a‖)
  refine ⟨D,?_⟩
  intro i
  by_cases hi : i ≤ 0
  · rw [extendedVertex_left P a i hi,R418.toPlane_add,R418.toPlane_zsmul,add_sub_cancel_right]
    exact (le_max_left _ _).trans (le_max_right _ _)
  by_cases hi' : i ≤ (P.length : ℤ)
  · rw [extendedVertex_middle P a i (by omega) hi']
    have hk : i.toNat < P.length+1 := by omega
    have h := hC (Set.mem_range_self (⟨i.toNat,hk⟩ : Fin (P.length+1)))
    have he : (i.toNat : ℝ) = i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    change ‖toPlane (P.getVert i.toNat)-(i.toNat : ℝ) • toPlane a‖ ≤ C at h
    rw [he] at h
    exact h.trans (le_max_left _ _)
  · rw [extendedVertex_right P a i (lt_of_not_ge hi'),R418.toPlane_add,R418.toPlane_zsmul]
    have he : toPlane q+((i-(P.length : ℤ) : ℤ) : ℝ) • toPlane a-(i : ℝ) • toPlane a =
        toPlane q-(P.length : ℝ) • toPlane a := by push_cast; module
    rw [he]
    exact (le_max_right _ _).trans (le_max_right _ _)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
