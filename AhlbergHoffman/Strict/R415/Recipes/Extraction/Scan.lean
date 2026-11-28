/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # The record scan of the cut columns, piece by piece

The cut columns `v 0, …, v m`
form one integer walk together with the terminal jumps `0 → v 0` and
`v m → J`. A unit piece `i` (geometrically regular and not removed) has
`v i < v (i+1)` and expands into the unit wall steps `v i → v i + 1 → ⋯ → v (i+1)`.
Every other piece is a jump.

A unit piece is `Clean` when all its unit steps are record steps: `v i` is the
running maximum of `0, v 0, …, v i` and `v (i+1) ≤ J`. Then

* `clean_columns_lt`: the column ranges `[v i, v (i+1))` of clean pieces are
  disjoint and chronologically increasing, and lie in `[0, J)`;
* `scan_omission_bound`: `J - ∑_{clean} (v(i+1) - v i)` is at most the positive
  jumps of the non-clean pieces and of the terminal jumps (`j_n - q_rec ≤ P`);
* `scan_rejected_bound`: the number of non-clean unit pieces is at most the
  negative jumps of the non-unit pieces and of the terminal jumps (`|𝒞_rec| ≤ D`).

Both bounds are proved by the frontier `min J (running maximum)` telescope; no
expanded step walk is needed.
-/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- Running maximum of `0, v 0, …, v h`. -/
def runMax (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => max 0 (v 0)
  | h + 1 => max (runMax v h) (v (h + 1))

theorem runMax_succ (v : ℕ → ℤ) (h : ℕ) : runMax v (h + 1) = max (runMax v h) (v (h + 1)) := rfl

theorem le_runMax_self (v : ℕ → ℤ) (h : ℕ) : v h ≤ runMax v h := by
  cases h with
  | zero => exact le_max_right _ _
  | succ _ => exact le_max_right _ _

theorem runMax_nonneg (v : ℕ → ℤ) (h : ℕ) : 0 ≤ runMax v h := by
  induction h with
  | zero => exact le_max_left _ _
  | succ h ih => exact ih.trans (le_max_left _ _)

theorem runMax_mono (v : ℕ → ℤ) : Monotone (runMax v) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem le_runMax {v : ℕ → ℤ} {h h' : ℕ} (hh : h ≤ h') : v h ≤ runMax v h' :=
  (le_runMax_self v h).trans (runMax_mono v hh)

/-- A unit piece all of whose unit steps are record steps. -/
def Clean (v : ℕ → ℤ) (J : ℤ) (i : ℕ) : Prop := runMax v i ≤ v i ∧ v (i + 1) ≤ J

instance (v : ℕ → ℤ) (J : ℤ) (i : ℕ) : Decidable (Clean v J i) := by
  unfold Clean; infer_instance

theorem Clean.nonneg {v : ℕ → ℤ} {J : ℤ} {i : ℕ} (h : Clean v J i) : 0 ≤ v i :=
  (runMax_nonneg v i).trans h.1

/-- Clean pieces have chronologically increasing, disjoint column ranges. -/
theorem clean_columns_lt {v : ℕ → ℤ} {J : ℤ} {i i' : ℕ} (hi' : Clean v J i') (hii' : i < i') :
    v (i + 1) ≤ v i' :=
  (le_runMax (by omega : i + 1 ≤ i')).trans hi'.1

/-- The frontier `min J (running maximum)` at cut `h`. -/
def frontier (v : ℕ → ℤ) (J : ℤ) (h : ℕ) : ℤ := min J (runMax v h)

theorem frontier_step_le (v : ℕ → ℤ) (J : ℤ) (i : ℕ) :
    frontier v J (i + 1) - frontier v J i ≤ max (v (i + 1) - v i) 0 := by
  unfold frontier
  rw [runMax_succ]
  have hv := le_runMax_self v i
  rcases le_total (v (i + 1)) (runMax v i) with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]
    have : min J (v (i + 1)) - min J (runMax v i) ≤ v (i + 1) - runMax v i := by
      rcases le_total J (runMax v i) with hJ | hJ
      · rw [min_eq_left hJ, min_eq_left (hJ.trans h)]; omega
      · rw [min_eq_right hJ]; omega
    exact this.trans ((by omega : v (i + 1) - runMax v i ≤ v (i + 1) - v i).trans (le_max_left _ _))

theorem frontier_step_clean {v : ℕ → ℤ} {J : ℤ} {i : ℕ} (hc : Clean v J i)
    (hunit : v i < v (i + 1)) : frontier v J (i + 1) - frontier v J i = v (i + 1) - v i := by
  have hv := le_runMax_self v i
  have heq : runMax v i = v i := le_antisymm hc.1 hv
  unfold frontier
  rw [runMax_succ, heq, max_eq_right hunit.le, min_eq_right hc.2,
    min_eq_right (hunit.le.trans hc.2)]

theorem frontier_step_unit_not_clean {v : ℕ → ℤ} {J : ℤ} {i : ℕ} (hc : ¬ Clean v J i)
    (hunit : v i < v (i + 1)) : frontier v J (i + 1) - frontier v J i ≤ v (i + 1) - v i - 1 := by
  have hv := le_runMax_self v i
  unfold Clean at hc
  unfold frontier
  rw [runMax_succ]
  by_cases h1 : runMax v i ≤ v i
  · have h2 : J < v (i + 1) := by
      by_contra h; exact hc ⟨h1, not_lt.mp h⟩
    have heq : runMax v i = v i := le_antisymm h1 hv
    rw [heq, max_eq_right hunit.le, min_eq_left h2.le]
    rcases le_total J (v i) with hJ | hJ
    · rw [min_eq_left hJ]; omega
    · rw [min_eq_right hJ]; omega
  · push Not at h1
    rcases le_total (v (i + 1)) (runMax v i) with h | h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]
      rcases le_total J (runMax v i) with hJ | hJ
      · rw [min_eq_left hJ, min_eq_left (hJ.trans h)]; omega
      · rw [min_eq_right hJ]
        rcases le_total J (v (i + 1)) with hJ' | hJ'
        · rw [min_eq_left hJ']; omega
        · rw [min_eq_right hJ']; omega

theorem sum_frontier_steps (v : ℕ → ℤ) (J : ℤ) (m : ℕ) :
    (∑ i ∈ range m, (frontier v J (i + 1) - frontier v J i)) =
      frontier v J m - frontier v J 0 :=
  sum_range_sub (frontier v J) m

theorem frontier_zero_le (v : ℕ → ℤ) (J : ℤ) : frontier v J 0 ≤ max (v 0) 0 := by
  unfold frontier runMax
  rw [max_comm]
  exact min_le_right _ _

theorem frontier_ge (v : ℕ → ℤ) (J : ℤ) (h : ℕ) : min J (v h) ≤ frontier v J h :=
  min_le_min le_rfl (le_runMax_self v h)

/-- **Omissions are paid by positive jumps.** -/
theorem scan_omission_bound (v : ℕ → ℤ) (J : ℤ) (m : ℕ) (G : Finset ℕ) (hG : G ⊆ range m)
    (hclean : ∀ i ∈ G, Clean v J i) (hunit : ∀ i ∈ G, v i < v (i + 1)) :
    J - ∑ i ∈ G, (v (i + 1) - v i) ≤
      max (v 0) 0 + (∑ i ∈ range m \ G, max (v (i + 1) - v i) 0) + max (J - v m) 0 := by
  have htel := sum_frontier_steps v J m
  rw [← sum_sdiff hG] at htel
  have hG' : (∑ i ∈ G, (frontier v J (i + 1) - frontier v J i)) = ∑ i ∈ G, (v (i + 1) - v i) :=
    sum_congr rfl fun i hi => frontier_step_clean (hclean i hi) (hunit i hi)
  have hrest : (∑ i ∈ range m \ G, (frontier v J (i + 1) - frontier v J i)) ≤
      ∑ i ∈ range m \ G, max (v (i + 1) - v i) 0 :=
    sum_le_sum fun i _ => frontier_step_le v J i
  have h0 := frontier_zero_le v J
  have hm := frontier_ge v J m
  have hm' : J - frontier v J m ≤ max (J - v m) 0 := by
    rcases le_total J (v m) with h | h
    · rw [min_eq_left h] at hm; exact (by omega : J - frontier v J m ≤ 0).trans (le_max_right _ _)
    · rw [min_eq_right h] at hm; exact (by omega : J - frontier v J m ≤ J - v m).trans (le_max_left _ _)
  omega

/-- **Rejected unit pieces are paid by negative jumps.** -/
theorem scan_rejected_bound (v : ℕ → ℤ) (J : ℤ) (m : ℕ) (U : Finset ℕ) (hU : U ⊆ range m)
    (hunit : ∀ i ∈ U, v i < v (i + 1)) :
    ((U.filter fun i => ¬ Clean v J i).card : ℤ) ≤
      max (-v 0) 0 + (∑ i ∈ range m \ U, max (v i - v (i + 1)) 0) + max (v m - J) 0 := by
  set r : ℕ → ℤ := fun i => (v (i + 1) - v i) - (frontier v J (i + 1) - frontier v J i)
  have htel : (∑ i ∈ range m, r i) = (v m - v 0) - (frontier v J m - frontier v J 0) := by
    simp only [r]
    rw [sum_sub_distrib, sum_range_sub v m, sum_frontier_steps]
  rw [← sum_sdiff hU] at htel
  have hUr : ((U.filter fun i => ¬ Clean v J i).card : ℤ) ≤ ∑ i ∈ U, r i := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_le_sum
    intro i hi
    have hle := frontier_step_le v J i
    rw [max_eq_left (by have := hunit i hi; omega)] at hle
    by_cases hc : Clean v J i
    · simp only [hc, not_true_eq_false, ↓reduceIte, r]; omega
    · have := frontier_step_unit_not_clean hc (hunit i hi)
      simp only [hc, not_false_eq_true, ↓reduceIte, Nat.cast_one, r]; omega
  have hrest : -(∑ i ∈ range m \ U, r i) ≤ ∑ i ∈ range m \ U, max (v i - v (i + 1)) 0 := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    have hle := frontier_step_le v J i
    simp only [r]
    have key : -(v (i + 1) - v i - (frontier v J (i + 1) - frontier v J i)) ≤
        max (v i - v (i + 1)) 0 := by
      rcases le_total (v (i + 1) - v i) 0 with h | h
      · rw [max_eq_right h] at hle; exact le_max_of_le_left (by omega)
      · rw [max_eq_left h] at hle; exact le_max_of_le_right (by omega)
    exact key
  have h0 := frontier_zero_le v J
  have h0' : frontier v J 0 - v 0 ≤ max (-v 0) 0 := by
    rcases le_total (v 0) 0 with h | h
    · rw [max_eq_right h] at h0; exact (by omega : frontier v J 0 - v 0 ≤ -v 0).trans (le_max_left _ _)
    · rw [max_eq_left h] at h0; exact (by omega : frontier v J 0 - v 0 ≤ 0).trans (le_max_right _ _)
  have hm := frontier_ge v J m
  have hm' : v m - frontier v J m ≤ max (v m - J) 0 := by
    rcases le_total J (v m) with h | h
    · rw [min_eq_left h] at hm; exact (by omega : v m - frontier v J m ≤ v m - J).trans (le_max_left _ _)
    · rw [min_eq_right h] at hm; exact (by omega : v m - frontier v J m ≤ 0).trans (le_max_right _ _)
  omega

end AhlbergHoffman.Strict.R415.Recipes.Extraction
