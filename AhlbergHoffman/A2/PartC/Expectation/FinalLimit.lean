/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The final limit step of the expectation bound -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open Filter Topology

/-- Final step of the expectation bound: if for every `ε ∈ (0,1)` the sequence is eventually at most
`4ε + δ` for every `δ > 0`, then a nonnegative sequence tends to zero. -/
theorem expectationFinal_tendsto_zero (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, a k ≤ 4 * ε + δ) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  have := h (min (r / 8) (1 / 2)) (lt_min (by linarith) (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (r / 4) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp this
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  have h2 : min (r / 8) (1 / 2) ≤ r / 8 := min_le_left _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k)]
  linarith

/-- The arithmetic of `E S_k`: from `M (a - 2ε - δ) ≤ 36 + M (e + f)`, `e ≤ ε + δ'`, `M > 36/ε`
one gets `a ≤ 4ε + (δ + δ' + f)`. -/
theorem expectationFinal_count_bound {M : ℕ} {ε a e f δ δ' : ℝ} (hε : 0 < ε) (hM : 36 / ε < M)
    (hcount : (M : ℝ) * (a - 2 * ε - δ) ≤ 36 + M * (e + f)) (he : e ≤ ε + δ') :
    a ≤ 4 * ε + (δ + δ' + f) := by
  have hMpos : (0 : ℝ) < M := lt_trans (div_pos (by norm_num) hε) hM
  have h36 : 36 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]; rw [div_lt_iff₀ hε] at hM; linarith
  have h2 : (36 / (M : ℝ)) * M = 36 := by field_simp
  have : a - 2 * ε - δ ≤ 36 / M + (e + f) := by
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hMpos
    nlinarith
  linarith

end AhlbergHoffman.A2.PartC
