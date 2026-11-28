/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Ring

/-!
# Lattice staircases along a direction

A copy of the deterministic staircase of
`AhlbergHoffman/Strict/R415/Deterministic/Slots/Digital.lean`: the staircase distributes horizontal and
vertical unit steps by floors, so every step is a lattice edge and each coordinate stays within one lattice unit of the
straight line in direction `a`. Copied, not imported, so that the A2 development does not depend on
`AhlbergHoffman/Strict/R415`, whose import closure carries a global `MeasurableSpace Plane` instance.
-/

@[expose] public noncomputable section

open AhlbergHoffman.Planar Set

namespace AhlbergHoffman.A2.PartA.Staircase

def directionSign (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem directionSign_mul_abs (x : ℝ) : (directionSign x : ℝ) * |x| = x := by
  unfold directionSign
  split_ifs with h
  · rw [abs_of_neg h]
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (le_of_not_gt h)]
    simp only [Int.cast_one, one_mul]

theorem directionSign_sq (x : ℝ) : directionSign x * directionSign x = 1 := by
  unfold directionSign
  split <;> norm_num

def digitalVertex (θ : ℝ) (sx sy i : ℤ) : ℤ × ℤ :=
  (sx * ⌊θ * i⌋, sy * (i - ⌊θ * i⌋))

theorem digitalVertex_adjacent (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (sx sy : ℤ) (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1) (i : ℤ) :
    grid.Adj (digitalVertex θ sx sy i) (digitalVertex θ sx sy (i + 1)) := by
  have hlo : ⌊θ * (i : ℝ)⌋ ≤ ⌊θ * ((i : ℝ) + 1)⌋ :=
    Int.floor_mono (by nlinarith only [hθ])
  have hhi : ⌊θ * ((i : ℝ) + 1)⌋ ≤ ⌊θ * (i : ℝ)⌋ + 1 := by
    calc ⌊θ * ((i : ℝ) + 1)⌋ ≤ ⌊θ * (i : ℝ) + 1⌋ :=
        Int.floor_mono (by nlinarith only [hθ'])
      _ = _ := Int.floor_add_one _
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    simp only [digitalVertex, Int.cast_add, Int.cast_one, neg_one_mul, one_mul,
      grid, SimpleGraph.fromRel_adj, Prod.mk_add_mk, ne_eq, Prod.mk.injEq, add_zero] <;> omega

/-- Each coordinate differs from its linear target by at most one lattice unit. -/
theorem digitalVertex_error (θ : ℝ) (sx sy : ℤ)
    (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1) (i : ℤ) :
    |(digitalVertex θ sx sy i).1 - (sx : ℝ) * θ * i| ≤ 1 ∧
    |(digitalVertex θ sx sy i).2 - (sy : ℝ) * (1 - θ) * i| ≤ 1 := by
  have hlo := Int.floor_le (θ * (i : ℝ))
  have hhi := Int.lt_floor_add_one (θ * (i : ℝ))
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
    simp only [digitalVertex, Int.cast_neg, Int.cast_one, Int.cast_sub,
      neg_one_mul, one_mul] <;> constructor <;> apply abs_le.mpr <;>
      constructor <;> nlinarith only [hlo, hhi]

def directionLength (a : Plane) : ℝ := |a 0| + |a 1|

def directionFraction (a : Plane) : ℝ := |a 0| / directionLength a

theorem directionFraction_bounds (a : Plane) (ha : 0 < directionLength a) :
    0 ≤ directionFraction a ∧ directionFraction a ≤ 1 := by
  exact ⟨div_nonneg (abs_nonneg _) ha.le,
    (div_le_one ha).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩

theorem directionLength_pos_of_ne_zero (a : Plane) (ha : a ≠ 0) : 0 < directionLength a := by
  by_contra h
  have hL : |a 0| + |a 1| ≤ 0 := le_of_not_gt h
  have h0 : a 0 = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [hL, abs_nonneg (a 1)]) (abs_nonneg _))
  have h1 : a 1 = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [hL, abs_nonneg (a 0)]) (abs_nonneg _))
  apply ha
  ext i
  change a i = 0
  have hall : ∀ j : Fin 2, a j = 0 := Fin.forall_fin_two.mpr ⟨h0, h1⟩
  exact hall i

/-- The staircase vertex number `i` in direction `a`. -/
def straightVertex (a : Plane) (i : ℤ) : ℤ × ℤ :=
  digitalVertex (directionFraction a) (directionSign (a 0)) (directionSign (a 1)) i

theorem straightVertex_adjacent (a : Plane) (ha : 0 < directionLength a) (i : ℤ) :
    grid.Adj (straightVertex a i) (straightVertex a (i + 1)) := by
  obtain ⟨hθ, hθ'⟩ := directionFraction_bounds a ha
  apply digitalVertex_adjacent _ hθ hθ'
  all_goals unfold directionSign; split <;> simp only [or_true, true_or]

theorem straightVertex_error (a : Plane) (ha : 0 < directionLength a) (i : ℤ) :
    |(straightVertex a i).1 - (i : ℝ) / directionLength a * a 0| ≤ 1 ∧
    |(straightVertex a i).2 - (i : ℝ) / directionLength a * a 1| ≤ 1 := by
  have hs (x : ℝ) : directionSign x = -1 ∨ directionSign x = 1 := by
    unfold directionSign
    split <;> simp only [or_true, true_or]
  have h := digitalVertex_error (directionFraction a) (directionSign (a 0))
    (directionSign (a 1)) (hs _) (hs _) i
  have he0 : (directionSign (a 0) : ℝ) * directionFraction a * i =
      (i : ℝ) / directionLength a * a 0 := by
    dsimp only [directionFraction]
    calc (directionSign (a 0) : ℝ) * (|a 0| / directionLength a) * i =
        ((directionSign (a 0) : ℝ) * |a 0|) * i / directionLength a := by ring
      _ = _ := by rw [directionSign_mul_abs]; ring
  have he1 : (directionSign (a 1) : ℝ) * (1 - directionFraction a) * i =
      (i : ℝ) / directionLength a * a 1 := by
    have hfrac : 1 - directionFraction a = |a 1| / directionLength a := by
      apply (eq_div_iff ha.ne').mpr
      dsimp only [directionFraction]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
      unfold directionLength
      ring
    rw [hfrac]
    calc (directionSign (a 1) : ℝ) * (|a 1| / directionLength a) * i =
        ((directionSign (a 1) : ℝ) * |a 1|) * i / directionLength a := by ring
      _ = _ := by rw [directionSign_mul_abs]; ring
  simpa only [straightVertex, he0, he1] using h

end AhlbergHoffman.A2.PartA.Staircase
