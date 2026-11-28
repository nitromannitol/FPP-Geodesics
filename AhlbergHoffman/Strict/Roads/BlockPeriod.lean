/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockCost

/-! # A full road period is the sum of its actual patch costs -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace AhlbergHoffman.Strict.Roads

theorem occurrenceCost_add (ω : Config) (p : ParametrizedWalk) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    occurrenceCost ω p a b + occurrenceCost ω p b c = occurrenceCost ω p a c := by
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    apply Finset.disjoint_left.2
    intro k hk hk'
    simp only [Finset.mem_Ico] at hk hk'
    omega
  unfold occurrenceCost
  rw [← Finset.sum_union hd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_union, Finset.mem_Ico]
  omega

theorem occurrenceCost_blocks {z : ℤ × ℤ} (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z)
    (ω : Config) (k : ℤ) (m : ℕ) :
    occurrenceCost ω (concatenatedWalk hz π) (blockStart (patchLengths hz π) k)
      (blockStart (patchLengths hz π) (k + m)) =
        ∑ j ∈ Finset.range m, (walkCost (ω ∘ Bridge.edgeShift ((k + j) • z)) (π (k + j)) : ℝ) := by
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero, occurrenceCost, Finset.Ico_self,
      Finset.sum_empty, Finset.range_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← occurrenceCost_block hz π ω (k + m), ← ih]
    have h0 := (blockStart_strictMono (patchLengths hz π)).monotone
      (show k ≤ k + (m : ℤ) by omega)
    have h1 := (blockStart_strictMono (patchLengths hz π)).monotone
      (show k + (m : ℤ) ≤ k + m + 1 by omega)
    simpa only [Nat.cast_succ, add_assoc] using (occurrenceCost_add ω (concatenatedWalk hz π) h0 h1).symm

theorem cutParameter_scaledConcatenated_int {z : ℤ × ℤ} (hz : z ≠ 0)
    (π : ℤ → grid.Walk 0 z) (m : ℕ+) (i : ℤ) :
    cutParameter (scaleClock (concatenatedWalk hz π) m) i =
      blockStart (patchLengths hz π) (i * (m : ℤ)) := by
  rw [scaleClock_cutParameter, cutParameter_concatenatedWalk]
  have he : (i : ℝ) * m = ((i * (m : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [he, blockCut_int]

theorem roadPeriodCost_scaledConcatenated {z : ℤ × ℤ} (hz : z ≠ 0)
    (π : ℤ → grid.Walk 0 z) (ω : Config) (m : ℕ+) (i : ℤ) :
    roadPeriodCost ω (scaleClock (concatenatedWalk hz π) m) i =
      ∑ j ∈ Finset.range (m : ℕ),
        (walkCost (ω ∘ Bridge.edgeShift ((i * (m : ℤ) + j) • z))
          (π (i * (m : ℤ) + j)) : ℝ) := by
  have hm : (0 : ℤ) < m := by exact_mod_cast m.pos
  have hca := cutParameter_scaledConcatenated_int hz π m i
  have hcb : cutParameter (scaleClock (concatenatedWalk hz π) m) (i + 1) =
      blockStart (patchLengths hz π) ((i + 1) * (m : ℤ)) := by
    simpa only [Int.cast_add, Int.cast_one] using cutParameter_scaledConcatenated_int hz π m (i + 1)
  rw [roadPeriodCost_eq_occurrenceCost ω _ i _ _ hca hcb
    ((blockStart_strictMono _).monotone (by nlinarith only [hm]))]
  change occurrenceCost ω (concatenatedWalk hz π) _ _ = _
  have he : (i + 1) * (m : ℤ) = i * m + (m : ℤ) := by ring
  rw [he]
  exact occurrenceCost_blocks hz π ω (i * m) (m : ℕ)

end AhlbergHoffman.Strict.Roads
