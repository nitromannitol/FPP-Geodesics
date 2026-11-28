/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Splice
public import AhlbergHoffman.A2.PartA.StaircaseDigitalAux
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Simple lattice rays in a prescribed narrow cone
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open Planar R418
open Staircase

theorem exists_staircase_ray {u : Plane} (hu : u ≠ 0) (z : ℤ × ℤ) :
    ∃ e : ℕ → ℤ × ℤ, Planar.IsRay squareLattice e ∧ e 0 = z ∧
      ∀ n : ℕ, ‖toPlane (e n) - (toPlane z +
        ((n : ℝ) / directionLength u) • u)‖ ≤ 2 := by
  have hD := directionLength_pos_of_ne_zero u hu
  let e : ℕ → ℤ × ℤ := fun n => straightVertex u n + z
  have hinj : Function.Injective (straightVertex u) := by
    have hcoord (i : ℤ) : directionSign (u 0) * (straightVertex u i).1 +
        directionSign (u 1) * (straightVertex u i).2 = i := by
      dsimp only [straightVertex, digitalVertex]
      calc
        _ = (directionSign (u 0) * directionSign (u 0)) * ⌊directionFraction u * i⌋ +
            (directionSign (u 1) * directionSign (u 1)) * (i - ⌊directionFraction u * i⌋) := by
              ring
        _ = i := by rw [directionSign_sq, directionSign_sq]; ring
    intro i j hij
    rw [← hcoord i, ← hcoord j, hij]
  refine ⟨e, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n
    apply squareLattice_adj_add_iff.mpr
    rw [← Glue.grid_eq_squareLattice]
    simpa only [Nat.cast_add, Nat.cast_one] using straightVertex_adjacent u hD (n : ℤ)
  · intro i j hij
    have := hinj (add_right_cancel hij)
    exact_mod_cast this
  · simp only [e, Nat.cast_zero, straightVertex, digitalVertex, Int.cast_zero, mul_zero,
      Int.floor_zero, sub_zero, Prod.mk_zero_zero, zero_add]
  · intro n
    let w : Plane := toPlane (straightVertex u n) - ((n : ℝ) / directionLength u) • u
    have hw : toPlane (e n) - (toPlane z + ((n : ℝ) / directionLength u) • u) = w := by
      change toPlane (straightVertex u n + z) - _ = _
      rw [toPlane_add]
      dsimp only [w]
      abel
    rw [hw]
    have hb := straightVertex_error u hD (n : ℤ)
    have h₀ : |w 0| ≤ 1 := hb.1
    have h₁ : |w 1| ≤ 1 := hb.2
    have hn := norm_nonneg w
    have hs := Convex.norm_sq_eq w
    have h₀' := abs_le.mp h₀
    have h₁' := abs_le.mp h₁
    nlinarith only [hn, hs, h₀'.1, h₀'.2, h₁'.1, h₁'.2,
      sq_nonneg (w 0 - 1), sq_nonneg (w 0 + 1),
      sq_nonneg (w 1 - 1), sq_nonneg (w 1 + 1)]

end AhlbergHoffman.A2.PartA
