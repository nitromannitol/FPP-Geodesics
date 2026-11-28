/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RecordAgreement
public import AhlbergHoffman.Strict.Roads.ClockScale

/-! # Exact finite-patch dependence of the full closed-window record -/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem blockCut_agree_interval {l l' : ℤ → ℕ+} {a b : ℤ} {t : ℝ}
    (hl : ∀ k ∈ Finset.Icc a b, l k = l' k) (ht : ⌊t⌋ ∈ Finset.Icc a b) :
    blockCut l t = blockCut l' t + (blockStart l a - blockStart l' a : ℤ) := by
  have hs := blockStart_agree_interval hl (k := ⌊t⌋)
    ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (by omega)⟩
  unfold blockCut
  rw [hs, hl _ ht]
  push_cast
  ring

theorem blockPoint_agree_interval {z : ℤ × ℤ} (hz : z ≠ 0)
    {π π' : ℤ → grid.Walk 0 z} {a b : ℤ}
    (hπ : ∀ k ∈ Finset.Icc a b, π k = π' k) {u : ℝ}
    (hu : (blockStart (patchLengths hz π) a : ℝ) ≤ u ∧
      u ≤ blockStart (patchLengths hz π) (b + 1)) :
    walkPoint (concatenatedWalk hz π) u = walkPoint (concatenatedWalk hz π')
      (u - (blockStart (patchLengths hz π) a - blockStart (patchLengths hz π') a : ℤ)) := by
  let l := patchLengths hz π
  let l' := patchLengths hz π'
  let D := blockStart l a - blockStart l' a
  have hl : ∀ k ∈ Finset.Icc a b, l k = l' k := by
    intro k hk
    apply Subtype.ext
    exact congrArg SimpleGraph.Walk.length (hπ k hk)
  change (blockStart l a : ℝ) ≤ u ∧ u ≤ blockStart l (b + 1) at hu
  by_cases he : u = (blockStart l (b + 1) : ℝ)
  · have hab : a ≤ b + 1 := (blockStart_strictMono l).le_iff_le.mp (by exact_mod_cast he ▸ hu.1)
    have hs := blockStart_agree_interval hl (k := b + 1) ⟨hab, le_rfl⟩
    have he' : u - (D : ℝ) = (blockStart l' (b + 1) : ℝ) := by
      rw [he]
      dsimp only [D]
      exact_mod_cast (show blockStart l (b + 1) - (blockStart l a - blockStart l' a) =
        blockStart l' (b + 1) by omega)
    change walkPoint (concatenatedWalk hz π) u = walkPoint (concatenatedWalk hz π') (u - D)
    rw [he', he, walkPoint_int, walkPoint_int]
    exact congrArg toPlane ((blockVertex_start hz π (b + 1)).trans (blockVertex_start hz π' (b + 1)).symm)
  · have hi0 : blockStart l a ≤ ⌊u⌋ := Int.le_floor.2 hu.1
    have hi1 : ⌊u⌋ < blockStart l (b + 1) := Int.floor_lt.2 (lt_of_le_of_ne hu.2 he)
    have hv0 := blockVertex_agree_interval hz hπ (i := ⌊u⌋) ⟨hi0, hi1.le⟩
    have hnext : blockStart l a ≤ ⌊u⌋ + 1 ∧ ⌊u⌋ + 1 ≤ blockStart l (b + 1) := ⟨by omega, by omega⟩
    have hv1 := blockVertex_agree_interval hz hπ (i := ⌊u⌋ + 1) hnext
    change walkPoint (concatenatedWalk hz π) u = walkPoint (concatenatedWalk hz π') (u - D)
    change (1 - (u - (⌊u⌋ : ℤ))) • toPlane (blockVertex hz π ⌊u⌋) +
      (u - (⌊u⌋ : ℤ)) • toPlane (blockVertex hz π (⌊u⌋ + 1)) = _
    change blockVertex hz π ⌊u⌋ = blockVertex hz π' (⌊u⌋ - D) at hv0
    change blockVertex hz π (⌊u⌋ + 1) = blockVertex hz π' (⌊u⌋ + 1 - D) at hv1
    simp only [walkPoint, Int.floor_sub_intCast, concatenatedWalk]
    rw [show ⌊u⌋ - D + 1 = ⌊u⌋ + 1 - D by omega, ← hv0, ← hv1]
    have hec : u - (D : ℝ) - (⌊u⌋ - D : ℤ) = u - (⌊u⌋ : ℤ) := by push_cast; ring
    rw [hec]

end AhlbergHoffman.Strict.Roads
