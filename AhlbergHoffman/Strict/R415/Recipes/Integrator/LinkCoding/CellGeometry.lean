/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! # The two-segment comparison path

Pure lattice geometry for the actual-world
conditional gauge proof.
`false` takes the vertical segment first; `true` takes the horizontal
segment first. Each path has exactly `8 * R` unit steps.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

def cellSquare (H : ℕ) (z : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {u | |u.1 - z.1| ≤ (H : ℤ) ∧ |u.2 - z.2| ≤ (H : ℤ)}

def referenceOffset (R : ℕ) : ℤ × ℤ := ((4 * R : ℕ), (4 * R : ℕ))

def detour (R : ℕ) (z : ℤ × ℤ) (horizontalFirst : Bool) (k : ℕ) : ℤ × ℤ :=
  if horizontalFirst then
    (z.1 + (min k (4 * R) : ℕ), z.2 + (k - 4 * R : ℕ))
  else (z.1 + (k - 4 * R : ℕ), z.2 + (min k (4 * R) : ℕ))

theorem detour_zero (R : ℕ) (z : ℤ × ℤ) (b : Bool) : detour R z b 0 = z := by
  cases b <;> simp only [detour, Bool.false_eq_true, ↓reduceIte, Nat.zero_min,
    Nat.zero_sub, Nat.cast_zero, add_zero, Prod.mk.eta]

theorem detour_end (R : ℕ) (z : ℤ × ℤ) (b : Bool) :
    detour R z b (8 * R) = z + referenceOffset R := by
  have hmin : min (8 * R) (4 * R) = 4 * R := min_eq_right (by omega)
  have hsub : 8 * R - 4 * R = 4 * R := by omega
  cases b <;> simp only [detour, Bool.false_eq_true, ↓reduceIte, hmin, hsub,
    referenceOffset]
    <;> rfl

theorem detour_adjacent (R : ℕ) (z : ℤ × ℤ) (b : Bool) (k : ℕ) :
    |(detour R z b (k + 1)).1 - (detour R z b k).1| +
      |(detour R z b (k + 1)).2 - (detour R z b k).2| ≤ 1 := by
  by_cases hk : k < 4 * R
  · have hm : min k (4 * R) = k := min_eq_left (by omega)
    have hm' : min (k + 1) (4 * R) = k + 1 := min_eq_left (by omega)
    have hs : k - 4 * R = 0 := by omega
    have hs' : k + 1 - 4 * R = 0 := by omega
    cases b <;> simp only [detour, Bool.false_eq_true, ↓reduceIte, hm, hm', hs, hs',
      Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_sub_add_left_eq_sub,
      add_sub_cancel_left, sub_self, abs_zero, abs_one, zero_add, add_zero, le_refl]
  · have hm : min k (4 * R) = 4 * R := min_eq_right (by omega)
    have hm' : min (k + 1) (4 * R) = 4 * R := min_eq_right (by omega)
    have hs : k + 1 - 4 * R = (k - 4 * R) + 1 := by omega
    cases b <;> simp only [detour, Bool.false_eq_true, ↓reduceIte, hm, hm', hs,
      Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, add_sub_cancel_left,
      sub_self, abs_zero, abs_one, zero_add, add_zero, le_refl]

theorem adjacent_axis {z z' : ℤ × ℤ}
    (h : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
    (z'.2 = z.2 ∧ |z'.1 - z.1| ≤ 1) ∨
      (z'.1 = z.1 ∧ |z'.2 - z.2| ≤ 1) := by
  rw [abs_sub_comm z'.1 z.1, abs_sub_comm z'.2 z.2]
  have h1 := le_abs_self (z.1 - z'.1)
  have h2 := neg_le_abs (z.1 - z'.1)
  have h3 := le_abs_self (z.2 - z'.2)
  have h4 := neg_le_abs (z.2 - z'.2)
  omega

/-- The H-padded path misses the symmetric difference of neighboring windows. -/
theorem detour_inter_square {H R : ℕ} (hR : H + 1 < R)
    {z z' : ℤ × ℤ} (b : Bool)
    (hz : if b then z'.1 = z.1 ∧ |z'.2 - z.2| ≤ 1
      else z'.2 = z.2 ∧ |z'.1 - z.1| ≤ 1) (k : ℕ) :
    cellSquare R z ∩ cellSquare H (detour R z b k) =
      cellSquare R z' ∩ cellSquare H (detour R z b k) := by
  ext u
  cases b <;> simp only [detour, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
  all_goals
    simp only [mem_inter_iff, cellSquare, mem_ofPred_eq, abs_le]
    by_cases hk : k ≤ 4 * R
    · rw [min_eq_left hk, Nat.sub_eq_zero_of_le hk]
      simp only [Nat.cast_zero, add_zero]
      rcases hz with ⟨heq, hdist⟩
      have hd := abs_le.mp hdist
      omega
    · rw [min_eq_right (by omega : 4 * R ≤ k)]
      rcases hz with ⟨heq, hdist⟩
      have hd := abs_le.mp hdist
      push_cast
      omega

theorem square_subset_neighbor {H R : ℕ} (hR : H + 1 ≤ R)
    {z z' : ℤ × ℤ} (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
    cellSquare H z ⊆ cellSquare R z' := by
  intro u hu
  have hx := le_abs_self (z.1 - z'.1)
  have hx' := neg_le_abs (z.1 - z'.1)
  have hy := le_abs_self (z.2 - z'.2)
  have hy' := neg_le_abs (z.2 - z'.2)
  simp only [cellSquare, mem_ofPred_eq, abs_le] at hu ⊢
  omega

theorem square_reference_disjoint {H R : ℕ} (hR : H + 1 < R)
    {z z' : ℤ × ℤ} (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
    Disjoint (cellSquare H (z + referenceOffset R)) (cellSquare R z') := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hx := le_abs_self (z.1 - z'.1)
  have hx' := neg_le_abs (z.1 - z'.1)
  have hy := le_abs_self (z.2 - z'.2)
  have hy' := neg_le_abs (z.2 - z'.2)
  simp only [cellSquare, referenceOffset, Prod.fst_add, Prod.snd_add,
    mem_ofPred_eq, abs_le] at hu hv
  push_cast at hu
  omega

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
