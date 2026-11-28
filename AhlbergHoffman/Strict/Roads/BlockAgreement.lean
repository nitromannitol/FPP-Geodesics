/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockCuts

/-! # Agreement on a finite interval of patches

Changing patches outside a nominal window changes the occurrence labels by
one integer. The physical vertices and nominal clock in the window agree.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem blockStart_agree_interval {l l' : ℤ → ℕ+} {a b : ℤ}
    (hl : ∀ k ∈ Finset.Icc a b, l k = l' k) {k : ℤ} (hk : a ≤ k ∧ k ≤ b + 1) :
    blockStart l k = blockStart l' k + (blockStart l a - blockStart l' a) := by
  have aux (n : ℕ) (hn : a + (n : ℤ) ≤ b + 1) :
      blockStart l (a + n) = blockStart l' (a + n) + (blockStart l a - blockStart l' a) := by
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero]; omega
    | succ n ih =>
      have hn' : a + (n : ℤ) ≤ b + 1 := by push_cast at hn; omega
      have he := hl (a + n) (by simp only [Finset.mem_Icc]; push_cast at hn; omega)
      have hi := ih hn'
      rw [Nat.cast_succ, ← add_assoc, blockStart_add_one, blockStart_add_one, he, hi]
      omega
  have he : k = a + ((k - a).toNat : ℤ) := by omega
  rw [he]
  exact aux _ (by omega)

theorem blockIndex_agree_interval {l l' : ℤ → ℕ+} {a b i : ℤ}
    (hl : ∀ k ∈ Finset.Icc a b, l k = l' k)
    (hi : blockStart l a ≤ i ∧ i < blockStart l (b + 1)) :
    blockIndex l' (i - (blockStart l a - blockStart l' a)) = blockIndex l i ∧
      blockIndex l i ∈ Finset.Icc a b := by
  let k := blockIndex l i
  have h0 : blockStart l k ≤ i := blockStart_blockIndex_le l i
  have h1 : i < blockStart l (k + 1) := lt_blockStart_blockIndex_add_one l i
  have hkb : k < b + 1 := (blockStart_strictMono l).lt_iff_lt.mp (h0.trans_lt hi.2)
  have hka : a ≤ k := by
    by_contra hh
    have hle : k + 1 ≤ a := by omega
    have hs := (blockStart_strictMono l).monotone hle
    omega
  have hs0 := blockStart_agree_interval hl (k := k) ⟨hka, hkb.le⟩
  have hs1 := blockStart_agree_interval hl (k := k + 1) ⟨by omega, by omega⟩
  constructor
  · apply (blockIndex_eq_iff l' _ k).2
    constructor <;> omega
  · exact Finset.mem_Icc.2 ⟨hka, by omega⟩

theorem blockNominal_agree_interval {l l' : ℤ → ℕ+} {a b i : ℤ}
    (hl : ∀ k ∈ Finset.Icc a b, l k = l' k)
    (hi : blockStart l a ≤ i ∧ i ≤ blockStart l (b + 1)) :
    blockNominal l i = blockNominal l' (i - (blockStart l a - blockStart l' a)) := by
  by_cases he : i = blockStart l (b + 1)
  · rw [he, blockNominal_start]
    have hab : a ≤ b + 1 := (blockStart_strictMono l).le_iff_le.mp (he ▸ hi.1)
    have hs := blockStart_agree_interval hl (k := b + 1) ⟨hab, le_rfl⟩
    rw [show blockStart l (b + 1) - (blockStart l a - blockStart l' a) =
      blockStart l' (b + 1) by omega, blockNominal_start]
  · obtain ⟨hk, hkmem⟩ := blockIndex_agree_interval hl ⟨hi.1, lt_of_le_of_ne hi.2 he⟩
    have hs := blockStart_agree_interval hl (k := blockIndex l i)
      ⟨(Finset.mem_Icc.mp hkmem).1, (Finset.mem_Icc.mp hkmem).2.trans (by omega)⟩
    rw [blockNominal, blockNominal, hk, ← hl _ hkmem]
    have hoff : i - blockStart l (blockIndex l i) =
        i - (blockStart l a - blockStart l' a) - blockStart l' (blockIndex l i) := by omega
    rw [hoff]

theorem blockClock_agree_interval {l l' : ℤ → ℕ+} {a b : ℤ}
    (hl : ∀ k ∈ Finset.Icc a b, l k = l' k) {u : ℝ}
    (hu : (blockStart l a : ℝ) ≤ u ∧ u ≤ blockStart l (b + 1)) :
    blockClock l u = blockClock l' (u - (blockStart l a - blockStart l' a : ℤ)) := by
  by_cases he : u = (blockStart l (b + 1) : ℝ)
  · have hab : a ≤ b + 1 := (blockStart_strictMono l).le_iff_le.mp (by exact_mod_cast he ▸ hu.1)
    have hs := blockStart_agree_interval hl (k := b + 1) ⟨hab, le_rfl⟩
    rw [he, blockClock_start, ← Int.cast_sub,
      show blockStart l (b + 1) - (blockStart l a - blockStart l' a) =
        blockStart l' (b + 1) by omega, blockClock_start]
  · have hi0 : blockStart l a ≤ ⌊u⌋ := Int.le_floor.2 hu.1
    have hi1 : ⌊u⌋ < blockStart l (b + 1) := Int.floor_lt.2 (lt_of_le_of_ne hu.2 he)
    change interpolateSequence (blockNominal l) u = interpolateSequence (blockNominal l') _
    unfold interpolateSequence
    rw [Int.floor_sub_intCast,
      ← blockNominal_agree_interval hl ⟨hi0, hi1.le⟩,
      show ⌊u⌋ - (blockStart l a - blockStart l' a) + 1 =
        (⌊u⌋ + 1) - (blockStart l a - blockStart l' a) by omega,
      ← blockNominal_agree_interval hl ⟨by omega, by omega⟩]
    push_cast
    ring

theorem blockVertex_agree_interval {z : ℤ × ℤ} (hz : z ≠ 0)
    {π π' : ℤ → grid.Walk 0 z} {a b i : ℤ}
    (hπ : ∀ k ∈ Finset.Icc a b, π k = π' k)
    (hi : blockStart (patchLengths hz π) a ≤ i ∧ i ≤ blockStart (patchLengths hz π) (b + 1)) :
    blockVertex hz π i = blockVertex hz π'
      (i - (blockStart (patchLengths hz π) a - blockStart (patchLengths hz π') a)) := by
  have hl : ∀ k ∈ Finset.Icc a b, patchLengths hz π k = patchLengths hz π' k := by
    intro k hk
    apply Subtype.ext
    exact congrArg SimpleGraph.Walk.length (hπ k hk)
  by_cases he : i = blockStart (patchLengths hz π) (b + 1)
  · rw [he, blockVertex_start]
    have hab : a ≤ b + 1 := (blockStart_strictMono _).le_iff_le.mp (he ▸ hi.1)
    have hs := blockStart_agree_interval hl (k := b + 1) ⟨hab, le_rfl⟩
    rw [show blockStart (patchLengths hz π) (b + 1) -
      (blockStart (patchLengths hz π) a - blockStart (patchLengths hz π') a) =
        blockStart (patchLengths hz π') (b + 1) by omega, blockVertex_start]
  · obtain ⟨hk, hkmem⟩ := blockIndex_agree_interval hl ⟨hi.1, lt_of_le_of_ne hi.2 he⟩
    have hs := blockStart_agree_interval hl (k := blockIndex (patchLengths hz π) i)
      ⟨(Finset.mem_Icc.mp hkmem).1, (Finset.mem_Icc.mp hkmem).2.trans (by omega)⟩
    rw [blockVertex, blockVertex, hk, ← hπ _ hkmem]
    congr 2
    omega

end AhlbergHoffman.Strict.Roads
