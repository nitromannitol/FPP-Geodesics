/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockWalk
public import AhlbergHoffman.Strict.Roads.Cuts

/-! # Exact nominal cuts inside finite patches -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

theorem blockClock_on_interval (l : ℤ → ℕ+) (k : ℤ) {u : ℝ}
    (hu : (blockStart l k : ℝ) ≤ u ∧ u ≤ blockStart l (k + 1)) :
    blockClock l u = (k : ℝ) + (u - blockStart l k) / (l k : ℝ) := by
  by_cases he : u = (blockStart l (k + 1) : ℝ)
  · rw [he, blockClock_start, blockStart_add_one]
    have hl : (l k : ℝ) ≠ 0 := by exact_mod_cast (l k).ne_zero
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_sub_cancel_left, div_self hl]
  · have hf0 : blockStart l k ≤ ⌊u⌋ := Int.le_floor.2 hu.1
    have hf1 : ⌊u⌋ < blockStart l (k + 1) := Int.floor_lt.2 (lt_of_le_of_ne hu.2 he)
    change interpolateSequence (blockNominal l) u = _
    unfold interpolateSequence
    rw [blockNominal_on_interval l k ⌊u⌋ ⟨hf0, hf1.le⟩,
      blockNominal_on_interval l k (⌊u⌋ + 1) ⟨by omega, by omega⟩]
    push_cast
    ring

def blockCut (l : ℤ → ℕ+) (t : ℝ) : ℝ :=
  blockStart l ⌊t⌋ + (t - (⌊t⌋ : ℤ)) * (l ⌊t⌋ : ℝ)

@[simp] theorem blockCut_int (l : ℤ → ℕ+) (k : ℤ) : blockCut l k = blockStart l k := by
  simp only [blockCut, Int.floor_intCast, sub_self, zero_mul, add_zero]

theorem blockCut_bounds (l : ℤ → ℕ+) (t : ℝ) :
    (blockStart l ⌊t⌋ : ℝ) ≤ blockCut l t ∧ blockCut l t ≤ blockStart l (⌊t⌋ + 1) := by
  have ht := Int.floor_le t
  have ht' := Int.lt_floor_add_one t
  have hl : (0 : ℝ) < l ⌊t⌋ := by exact_mod_cast (l ⌊t⌋).pos
  rw [blockStart_add_one]
  unfold blockCut
  push_cast
  constructor <;> nlinarith only [ht, ht', hl]

@[simp] theorem blockClock_blockCut (l : ℤ → ℕ+) (t : ℝ) :
    blockClock l (blockCut l t) = t := by
  rw [blockClock_on_interval l ⌊t⌋ (blockCut_bounds l t)]
  have hl : (l ⌊t⌋ : ℝ) ≠ 0 := by exact_mod_cast (l ⌊t⌋).ne_zero
  unfold blockCut
  field_simp
  ring

theorem cutParameter_concatenatedWalk {z : ℤ × ℤ} (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (t : ℝ) :
    cutParameter (concatenatedWalk hz π) t = blockCut (patchLengths hz π) t := by
  apply (blockClock_strictMono (patchLengths hz π)).injective
  exact (clock_cutParameter (concatenatedWalk hz π) t).trans
    (blockClock_blockCut (patchLengths hz π) t).symm

theorem lastParameter_eq_cutParameter_of_strictMono (p : ParametrizedWalk)
    (hp : StrictMono p.1.2) (b : ℝ) :
    sSup {u : ℝ | p.1.2 u ≤ b} = cutParameter p b := by
  have he : {u : ℝ | p.1.2 u ≤ b} = Iic (cutParameter p b) := by
    ext u
    change p.1.2 u ≤ b ↔ u ≤ cutParameter p b
    simpa only [clock_cutParameter] using
      (show p.1.2 u ≤ p.1.2 (cutParameter p b) ↔ u ≤ cutParameter p b from hp.le_iff_le)
  rw [he, csSup_Iic]

end AhlbergHoffman.Strict.Roads
