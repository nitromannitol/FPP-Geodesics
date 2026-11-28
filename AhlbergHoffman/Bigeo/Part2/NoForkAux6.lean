/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Absence of forks, helpers 6: the limit

The final limit: from
`n (2n+1)² p ≤ 8 (4n+1)² C (⌈εn⌉+1) + n (2n+1)² q_n` with `q_n → 0`, `p ≤ 50 C ε`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

theorem real_limit (pr C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) (q : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (2 * n + 1) ^ 2 * pr ≤
      8 * (4 * n + 1) ^ 2 * C * ((⌈ε * n⌉₊ : ℝ) + 1) + n * (2 * n + 1) ^ 2 * q n) :
    pr ≤ 50 * C * ε := by
  have hb : ∀ᶠ n : ℕ in atTop, pr ≤ 50 * C * ε + 100 * C * (1 / (n : ℝ)) + q n := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : (0 : ℝ) < n := by linarith
    have hceil : (⌈ε * n⌉₊ : ℝ) + 1 ≤ ε * n + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ε * n by positivity)
      linarith
    set D : ℝ := n * (2 * n + 1) ^ 2 with hD
    have hDpos : 0 < D := by positivity
    have hD4 : 4 * (n : ℝ) ^ 3 ≤ D := by rw [hD]; nlinarith [sq_nonneg (n : ℝ)]
    have hR : 8 * (4 * n + 1) ^ 2 * C * ((⌈ε * n⌉₊ : ℝ) + 1) ≤ 200 * n ^ 2 * C * (ε * n + 2) := by
      have h1 : (4 * (n : ℝ) + 1) ^ 2 ≤ 25 * n ^ 2 := by nlinarith
      have h2 : 0 ≤ C * ((⌈ε * n⌉₊ : ℝ) + 1) := by positivity
      calc 8 * (4 * (n : ℝ) + 1) ^ 2 * C * ((⌈ε * n⌉₊ : ℝ) + 1)
          = 8 * (4 * (n : ℝ) + 1) ^ 2 * (C * ((⌈ε * n⌉₊ : ℝ) + 1)) := by ring
        _ ≤ 8 * (25 * n ^ 2) * (C * ((⌈ε * n⌉₊ : ℝ) + 1)) := by gcongr
        _ ≤ 8 * (25 * n ^ 2) * (C * (ε * n + 2)) := by gcongr
        _ = _ := by ring
    have hpD : pr * D ≤ 200 * n ^ 2 * C * (ε * n + 2) + D * q n := by
      have : pr * D = n * (2 * n + 1) ^ 2 * pr := by rw [hD]; ring
      have h3 : D * q n = n * (2 * n + 1) ^ 2 * q n := by rw [hD]
      linarith
    have hpr : pr ≤ (200 * n ^ 2 * C * (ε * n + 2)) / D + q n := by
      have : pr ≤ (200 * n ^ 2 * C * (ε * n + 2) + D * q n) / D := by
        rw [le_div_iff₀ hDpos]; exact hpD
      rw [add_div, mul_div_cancel_left₀ _ hDpos.ne'] at this
      exact this
    have hdiv : (200 * (n : ℝ) ^ 2 * C * (ε * n + 2)) / D ≤
        (200 * (n : ℝ) ^ 2 * C * (ε * n + 2)) / (4 * n ^ 3) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hD4
    have hex : (200 * (n : ℝ) ^ 2 * C * (ε * n + 2)) / (4 * n ^ 3) =
        50 * C * ε + 100 * C * (1 / (n : ℝ)) := by
      field_simp
      ring
    linarith
  have hlim : Tendsto (fun n : ℕ => 50 * C * ε + 100 * C * (1 / (n : ℝ)) + q n) atTop
      (𝓝 (50 * C * ε + 100 * C * 0 + 0)) := by
    refine ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)).add hq)
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim hb

end AhlbergHoffman.Bigeo.Part2
