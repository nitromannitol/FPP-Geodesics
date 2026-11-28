/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Geometric tails with linear coefficients -/

public section

open Filter
open scoped Topology

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- A geometric series remains summable after multiplication by a linear coefficient. -/
theorem summable_linear_geometric (r C : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun l : ℕ => r ^ l * (C * (l + 1))) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)
  convert h.mul_left C using 1
  ext l
  simp only [pow_one]
  ring

/-- The linear geometric tail can be made arbitrarily small, uniformly in the scale. -/
theorem exists_linear_geometric_tail_le (r C η : ℝ)
    (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ ∀ s : ℝ, 0 ≤ s →
      ∑' l : ℕ, r ^ (l + L) * (C * ((l + L : ℕ) + 1) * s) ≤ η * s := by
  have ht := tendsto_sum_nat_add (f := fun l : ℕ => r ^ l * (C * (l + 1)))
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hη))
  refine ⟨max L 1, by omega, fun s hs => ?_⟩
  have heq : (fun l : ℕ => r ^ (l + max L 1) * (C * ((l + max L 1 : ℕ) + 1) * s)) =
      fun l : ℕ => (r ^ (l + max L 1) * (C * ((l + max L 1 : ℕ) + 1))) * s := by
    ext l; ring
  rw [heq, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hL _ (le_max_left _ _)).le hs

end AhlbergHoffman.Ordinary.CrossingEstimateAux
