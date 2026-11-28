/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Helpers for the boundary switch inequality

Walk surgery for `sideDist_four_point` (Part II, (3.1)): walks along a line
inside its range, and the exchange of suffixes at a common vertex of two walks inside a set.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- A walk along the consecutive vertices `ℓ m, ℓ (m + 1), …, ℓ n` of a line, `m ≤ n`: its support lies in
the range of `ℓ`. -/
theorem boundarySwitch_exists_walk_along {ℓ : ℤ → ℤ × ℤ} (hadj : ∀ n, grid.Adj (ℓ n) (ℓ (n + 1)))
    {m n : ℤ} (hmn : m ≤ n) :
    ∃ p : grid.Walk (ℓ m) (ℓ n), ∀ v ∈ p.support, v ∈ Set.range ℓ := by
  induction n, hmn using Int.leInduction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat (hadj n), fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hp v hv
    · rw [List.mem_singleton] at hv
      exact ⟨n + 1, hv.symm⟩

/-- Exchange of suffixes at a common vertex `v` of a walk `P` from `a` to `c` and a walk `Q` from `b` to `d`,
both inside `S`: the side distances `D(a, d) + D(b, c)` are at most the sum of the costs of `P` and `Q`. -/
theorem boundarySwitch_sideDist_swap_le (ω : Config) (S : Set (ℤ × ℤ)) {a b c d : ℤ × ℤ}
    (P : grid.Walk a c) (Q : grid.Walk b d) (hP : ∀ v ∈ P.support, v ∈ S)
    (hQ : ∀ v ∈ Q.support, v ∈ S) {v : ℤ × ℤ} (hvP : v ∈ P.support) (hvQ : v ∈ Q.support) :
    sideDist ω S a d + sideDist ω S b c ≤
      ((walkCost ω P : NNReal) : ENNReal) + ((walkCost ω Q : NNReal) : ENNReal) := by
  have hP1 : ∀ u ∈ (P.takeUntil v hvP).support, u ∈ S := fun u hu =>
    hP u (P.support_takeUntil_subset_support hvP hu)
  have hP2 : ∀ u ∈ (P.dropUntil v hvP).support, u ∈ S := fun u hu =>
    hP u (P.support_dropUntil_subset_support hvP hu)
  have hQ1 : ∀ u ∈ (Q.takeUntil v hvQ).support, u ∈ S := fun u hu =>
    hQ u (Q.support_takeUntil_subset_support hvQ hu)
  have hQ2 : ∀ u ∈ (Q.dropUntil v hvQ).support, u ∈ S := fun u hu =>
    hQ u (Q.support_dropUntil_subset_support hvQ hu)
  have hAD : sideDist ω S a d ≤
      (((walkCost ω (P.takeUntil v hvP)) + walkCost ω (Q.dropUntil v hvQ) : NNReal) : ENNReal) := by
    rw [← AhlbergHoffman.Glue.walkCost_append]
    refine sideDist_le_walkCost ω S _ fun u hu => ?_
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hP1 u hu
    · exact hQ2 u (List.mem_of_mem_tail hu)
  have hBC : sideDist ω S b c ≤
      (((walkCost ω (Q.takeUntil v hvQ)) + walkCost ω (P.dropUntil v hvP) : NNReal) : ENNReal) := by
    rw [← AhlbergHoffman.Glue.walkCost_append]
    refine sideDist_le_walkCost ω S _ fun u hu => ?_
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hQ1 u hu
    · exact hP2 u (List.mem_of_mem_tail hu)
  have hPc : walkCost ω P = walkCost ω (P.takeUntil v hvP) + walkCost ω (P.dropUntil v hvP) := by
    conv_lhs => rw [← P.take_spec hvP]
    rw [AhlbergHoffman.Glue.walkCost_append]
  have hQc : walkCost ω Q = walkCost ω (Q.takeUntil v hvQ) + walkCost ω (Q.dropUntil v hvQ) := by
    conv_lhs => rw [← Q.take_spec hvQ]
    rw [AhlbergHoffman.Glue.walkCost_append]
  calc sideDist ω S a d + sideDist ω S b c
      ≤ (((walkCost ω (P.takeUntil v hvP)) + walkCost ω (Q.dropUntil v hvQ) : NNReal) : ENNReal) +
        (((walkCost ω (Q.takeUntil v hvQ)) + walkCost ω (P.dropUntil v hvP) : NNReal) : ENNReal) :=
        add_le_add hAD hBC
    _ = ((walkCost ω P : NNReal) : ENNReal) + ((walkCost ω Q : NNReal) : ENNReal) := by
        rw [hPc, hQc]
        simp only [ENNReal.coe_add]
        ring

end AhlbergHoffman.A2.Prescribed
