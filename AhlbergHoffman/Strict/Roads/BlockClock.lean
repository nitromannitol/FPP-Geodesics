/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockStarts
public import AhlbergHoffman.Strict.Roads.ContinuousInterpolation
public import Mathlib.Topology.ContinuousMap.Basic

/-! # The nominal clock of the two-sided patch concatenation

A whole patch occupies one unit of nominal time; its occurrence clock is
proportional to its own positive length. The clock is continuous and proper
without inserting any extra traversals.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

def blockNominal (l : ℤ → ℕ+) (i : ℤ) : ℝ :=
  (blockIndex l i : ℝ) + (i - blockStart l (blockIndex l i) : ℤ) / (l (blockIndex l i) : ℝ)

@[simp] theorem blockNominal_start (l : ℤ → ℕ+) (k : ℤ) :
    blockNominal l (blockStart l k) = k := by
  simp only [blockNominal, blockIndex_start, sub_self, Int.cast_zero, zero_div, add_zero]

theorem blockNominal_on_interval (l : ℤ → ℕ+) (k i : ℤ)
    (hi : blockStart l k ≤ i ∧ i ≤ blockStart l (k + 1)) :
    blockNominal l i = (k : ℝ) + ((i - blockStart l k : ℤ) : ℝ) / (l k : ℝ) := by
  by_cases he : i = blockStart l (k + 1)
  · rw [he, blockNominal_start, blockStart_add_one]
    have hl : (l k : ℝ) ≠ 0 := by exact_mod_cast (l k).ne_zero
    simp only [add_sub_cancel_left, Int.cast_natCast, div_self hl, Int.cast_add, Int.cast_one]
  · have hh := (blockIndex_eq_iff l i k).2 ⟨hi.1, lt_of_le_of_ne hi.2 he⟩
    simp only [blockNominal, hh]

theorem blockNominal_strictMono (l : ℤ → ℕ+) : StrictMono (blockNominal l) := by
  apply strictMono_int_of_lt_succ
  intro i
  let k := blockIndex l i
  have h0 := blockStart_blockIndex_le l i
  have h1 := lt_blockStart_blockIndex_add_one l i
  change blockStart l k ≤ i at h0
  change i < blockStart l (k + 1) at h1
  rw [blockNominal_on_interval l k i ⟨h0, h1.le⟩,
    blockNominal_on_interval l k (i + 1) ⟨by omega, by omega⟩]
  have hl : (0 : ℝ) < l k := by exact_mod_cast (l k).pos
  apply add_lt_add_of_le_of_lt le_rfl
  apply (div_lt_div_iff_of_pos_right hl).2
  push_cast
  linarith

def blockClock (l : ℤ → ℕ+) : C(ℝ, ℝ) :=
  ⟨interpolateSequence (blockNominal l), continuous_interpolateSequence _⟩

@[simp] theorem blockClock_int (l : ℤ → ℕ+) (i : ℤ) : blockClock l i = blockNominal l i :=
  interpolateSequence_int _ _

@[simp] theorem blockClock_start (l : ℤ → ℕ+) (k : ℤ) : blockClock l (blockStart l k) = k := by
  rw [blockClock_int, blockNominal_start]

theorem blockClock_strictMono (l : ℤ → ℕ+) : StrictMono (blockClock l) :=
  strictMono_interpolateSequence (blockNominal_strictMono l)

theorem blockClock_tendsto_atTop (l : ℤ → ℕ+) : Tendsto (blockClock l) atTop atTop := by
  apply (blockClock_strictMono l).monotone.tendsto_atTop_atTop
  intro b
  obtain ⟨k, hk⟩ := exists_int_gt b
  exact ⟨blockStart l k, by simpa only [blockClock_start] using hk.le⟩

theorem blockClock_tendsto_atBot (l : ℤ → ℕ+) : Tendsto (blockClock l) atBot atBot := by
  apply (blockClock_strictMono l).monotone.tendsto_atBot_atBot
  intro b
  obtain ⟨k, hk⟩ := exists_int_lt b
  exact ⟨blockStart l k, by simpa only [blockClock_start] using hk.le⟩

theorem blockClock_finite_occurrences (l : ℤ → ℕ+) (a b : ℝ) :
    {i : ℤ | blockClock l i ≤ b ∧ a ≤ blockClock l (i + 1)}.Finite := by
  obtain ⟨k, hk⟩ := exists_int_lt a
  obtain ⟨j, hj⟩ := exists_int_gt b
  apply (Set.finite_Icc (blockStart l k - 1) (blockStart l j)).subset
  intro i hi
  have h1 : (blockStart l k : ℝ) < (i + 1 : ℤ) := by
    apply (blockClock_strictMono l).lt_iff_lt.mp
    rw [blockClock_start]
    exact hk.trans_le (by simpa only [Int.cast_add, Int.cast_one] using hi.2)
  have h2 : (i : ℝ) < blockStart l j := by
    apply (blockClock_strictMono l).lt_iff_lt.mp
    rw [blockClock_start]
    exact hi.1.trans_lt hj
  have h1' : blockStart l k < i + 1 := by exact_mod_cast h1
  have h2' : i < blockStart l j := by exact_mod_cast h2
  exact ⟨by omega, h2'.le⟩

theorem blockNominal_reindex {l l' : ℤ → ℕ+} (k : ℤ)
    (hl : ∀ j, l (j + k) = l' j) (i : ℤ) :
    blockNominal l (i + blockStart l k) = blockNominal l' i + k := by
  rw [blockNominal, blockIndex_reindex k hl, blockStart_reindex k hl, hl, blockNominal]
  push_cast
  ring

theorem blockClock_reindex {l l' : ℤ → ℕ+} (k : ℤ)
    (hl : ∀ j, l (j + k) = l' j) (u : ℝ) :
    blockClock l (u + blockStart l k) = blockClock l' u + k :=
  interpolateSequence_reindex _ _ _ _ (blockNominal_reindex k hl) u

end AhlbergHoffman.Strict.Roads
