/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.OccurrenceCost
public import AhlbergHoffman.Strict.Roads.ClockScale

/-! # Physical costs of the concatenated finite patches -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace AhlbergHoffman.Strict.Roads

theorem occurrenceCost_block {z : ℤ × ℤ} (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z)
    (ω : Config) (k : ℤ) :
    occurrenceCost ω (concatenatedWalk hz π) (blockStart (patchLengths hz π) k)
      (blockStart (patchLengths hz π) (k + 1)) =
        (walkCost (ω ∘ Bridge.edgeShift (k • z)) (π k) : ℝ) := by
  classical
  let l := patchLengths hz π
  have hlen : (l k : ℕ) = (π k).length := rfl
  rw [walkCost_eq_sum_getVert]
  unfold occurrenceCost
  let f : (i : ℤ) → i ∈ Finset.Ico (blockStart l k) (blockStart l (k + 1)) → Fin (π k).length :=
    fun i hi => ⟨(i - blockStart l k).toNat, by
      have hh := Finset.mem_Ico.mp hi
      have hs := blockStart_add_one l k
      change blockStart l (k + 1) = blockStart l k + ((π k).length : ℤ) at hs
      omega⟩
  apply Finset.sum_bij f
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj he
    have hi0 := (Finset.mem_Ico.mp hi).1
    have hj0 := (Finset.mem_Ico.mp hj).1
    have he' := congrArg Fin.val he
    change (i - blockStart l k).toNat = (j - blockStart l k).toNat at he'
    omega
  · intro j _
    refine ⟨blockStart l k + j, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      rw [blockStart_add_one]
      change blockStart l k ≤ blockStart l k + (j : ℕ) ∧
        blockStart l k + (j : ℕ) < blockStart l k + ((π k).length : ℤ)
      have hj := j.isLt
      omega
    · apply Fin.ext
      change (blockStart l k + (j : ℕ) - blockStart l k).toNat = j
      omega
  · intro i hi
    have hi0 := (Finset.mem_Ico.mp hi).1
    have hi1 := (Finset.mem_Ico.mp hi).2
    have hi0' : blockStart (patchLengths hz π) k ≤ i := hi0
    have hi1' : i < blockStart (patchLengths hz π) (k + 1) := hi1
    have hv0 := blockVertex_on_interval hz π k i ⟨hi0', hi1'.le⟩
    have hv1 := blockVertex_on_interval hz π k (i + 1) ⟨by omega, by omega⟩
    have hoff : (i + 1 - blockStart l k).toNat = (i - blockStart l k).toNat + 1 := by omega
    change blockVertex hz π i = (π k).getVert (f i hi) + k • z at hv0
    change blockVertex hz π (i + 1) = (π k).getVert (i + 1 - blockStart l k).toNat + k • z at hv1
    rw [hoff] at hv1
    change (ω ⟨s(blockVertex hz π i, blockVertex hz π (i + 1)), _⟩ : ℝ) = _
    apply congrArg (fun e : Edge => (ω e : ℝ))
    apply Subtype.ext
    change s(blockVertex hz π i, blockVertex hz π (i + 1)) =
      Sym2.map (fun x => x + k • z) s((π k).getVert (f i hi), (π k).getVert ((f i hi : ℕ) + 1))
    rw [hv0, hv1]
    rfl

end AhlbergHoffman.Strict.Roads
