/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Geometric tails for the mean norm excess

Source: Part I, Section 3 (choice of M: "summing the geometric tail of J").

For `0 ≤ q < 1` the finite sums `∑_{G ≤ l < L} q^l (l + 1)` are bounded, uniformly in `L`, by the tail of the
convergent series `∑ q^l (l + 1)`, hence by any prescribed `c > 0` once `G` is large.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.NormExcessAux

/-- The series `∑ q^l (l + 1)` converges for `0 ≤ q < 1`. -/
theorem summable_pow_mul_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun l : ℕ => q ^ l * ((l : ℝ) + 1)) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have h2 := summable_geometric_of_lt_one hq0 hq1
  refine (h1.add h2).congr fun l => ?_
  simp only [pow_one]
  ring

/-- **Geometric tail** (Part I, Section 3). For `0 ≤ q < 1` and `c > 0` there is `G` such that every finite sum of
`q^l (l + 1)` over the indices `G ≤ l < L` is at most `c`. -/
theorem exists_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {c : ℝ} (hc : 0 < c) :
    ∃ G : ℕ, ∀ L : ℕ,
      ∑ l ∈ Finset.range L, (if G ≤ l then q ^ l * ((l : ℝ) + 1) else 0) ≤ c := by
  set f : ℕ → ℝ := fun l => q ^ l * ((l : ℝ) + 1) with hf
  have hsum : Summable f := summable_pow_mul_succ hq0 hq1
  have hnn : ∀ l, 0 ≤ f l := fun l => by positivity
  have htend := tendsto_sum_nat_add f
  obtain ⟨G, hG⟩ := ((tendsto_order.1 htend).2 c hc).exists
  refine ⟨G, fun L => ?_⟩
  have hfilter : (Finset.range L).filter (fun l => G ≤ l) = Finset.Ico G L := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_Ico_eq_sum_range]
  have hsum' : Summable (fun k => f (k + G)) := (summable_nat_add_iff G).2 hsum
  calc ∑ k ∈ Finset.range (L - G), f (G + k)
      = ∑ k ∈ Finset.range (L - G), f (k + G) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_comm]
    _ ≤ ∑' k, f (k + G) := hsum'.sum_le_tsum _ fun k _ => hnn _
    _ ≤ c := hG.le

end AhlbergHoffman.Ordinary.NormExcessAux
