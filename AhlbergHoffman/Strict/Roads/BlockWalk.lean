/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockClock
public import AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk
public import AhlbergHoffman.Bridge.Shift

/-! # The literal two-sided walk obtained by concatenating finite patches

All patches run from zero to one fixed nonzero lattice displacement. Their
translated copies are joined at the actual common endpoint. Edge occurrences
and their variable lengths are retained.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

variable {z : ℤ × ℤ}

def patchLengths (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (k : ℤ) : ℕ+ :=
  ⟨(π k).length, Nat.pos_of_ne_zero fun h => hz (SimpleGraph.Walk.eq_of_length_eq_zero h).symm⟩

def blockVertex (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (i : ℤ) : ℤ × ℤ :=
  let l := patchLengths hz π
  let k := blockIndex l i
  (π k).getVert (i - blockStart l k).toNat + k • z

@[simp] theorem blockVertex_start (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (k : ℤ) :
    blockVertex hz π (blockStart (patchLengths hz π) k) = k • z := by
  simp only [blockVertex, blockIndex_start, sub_self, Int.toNat_zero,
    SimpleGraph.Walk.getVert_zero, zero_add]

theorem blockVertex_on_interval (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (k i : ℤ)
    (hi : blockStart (patchLengths hz π) k ≤ i ∧
      i ≤ blockStart (patchLengths hz π) (k + 1)) :
    blockVertex hz π i = (π k).getVert (i - blockStart (patchLengths hz π) k).toNat + k • z := by
  by_cases he : i = blockStart (patchLengths hz π) (k + 1)
  · rw [he, blockVertex_start, blockStart_add_one]
    change (k + 1) • z = (π k).getVert (blockStart (patchLengths hz π) k + ((π k).length : ℤ) -
      blockStart (patchLengths hz π) k).toNat + k • z
    rw [add_sub_cancel_left, Int.toNat_natCast, SimpleGraph.Walk.getVert_length, add_zsmul, one_zsmul]
    exact add_comm _ _
  · have hh := (blockIndex_eq_iff (patchLengths hz π) i k).2 ⟨hi.1, lt_of_le_of_ne hi.2 he⟩
    simp only [blockVertex, hh]

theorem blockVertex_adj (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) (i : ℤ) :
    grid.Adj (blockVertex hz π i) (blockVertex hz π (i + 1)) := by
  let l := patchLengths hz π
  let k := blockIndex l i
  have h0 : blockStart l k ≤ i := blockStart_blockIndex_le l i
  have h1 : i < blockStart l (k + 1) := lt_blockStart_blockIndex_add_one l i
  change blockStart (patchLengths hz π) k ≤ i at h0
  change i < blockStart (patchLengths hz π) (k + 1) at h1
  rw [blockVertex_on_interval hz π k i ⟨h0, h1.le⟩,
    blockVertex_on_interval hz π k (i + 1) ⟨by omega, by omega⟩]
  have hlt : (i - blockStart l k).toNat < (π k).length := by
    have hh := blockOffset_bounds l i
    change 0 ≤ i - blockStart l k ∧ i - blockStart l k < ((π k).length : ℤ) at hh
    omega
  have hoff : (i + 1 - blockStart l k).toNat = (i - blockStart l k).toNat + 1 := by
    have h0' : blockStart l k ≤ i := h0
    omega
  rw [hoff]
  exact (Bridge.shiftIso (k • z)).map_rel_iff.2 ((π k).adj_getVert_succ hlt)

def concatenatedWalk (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z) : ParametrizedWalk :=
  ⟨(blockVertex hz π, blockClock (patchLengths hz π)), blockVertex_adj hz π,
    (blockClock_strictMono _).monotone, blockClock_tendsto_atBot _, blockClock_tendsto_atTop _,
    blockClock_finite_occurrences _, by
      have he : blockClock (patchLengths hz π) 0 = 0 := by
        simpa only [blockStart_zero, Int.cast_zero] using blockClock_start (patchLengths hz π) 0
      constructor
      · rw [← he]
        exact blockClock_strictMono _ (by norm_num)
      · exact he.ge⟩

theorem blockVertex_reindex (hz : z ≠ 0) {π π' : ℤ → grid.Walk 0 z} (k : ℤ)
    (hπ : ∀ j, π (j + k) = π' j) (i : ℤ) :
    blockVertex hz π (i + blockStart (patchLengths hz π) k) = blockVertex hz π' i + k • z := by
  have hl : ∀ j, patchLengths hz π (j + k) = patchLengths hz π' j := by
    intro j
    apply Subtype.ext
    exact congrArg SimpleGraph.Walk.length (hπ j)
  rw [blockVertex, blockIndex_reindex k hl, hπ, blockStart_reindex k hl, blockVertex]
  have hoff : i + blockStart (patchLengths hz π) k -
      (blockStart (patchLengths hz π') (blockIndex (patchLengths hz π') i) +
        blockStart (patchLengths hz π) k) =
      i - blockStart (patchLengths hz π') (blockIndex (patchLengths hz π') i) := by omega
  rw [hoff, add_zsmul, ← add_assoc]

end AhlbergHoffman.Strict.Roads
