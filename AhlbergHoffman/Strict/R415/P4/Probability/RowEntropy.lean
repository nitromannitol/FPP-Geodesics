/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.RowCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Arbitrarily small exponential rates for row counts -/

public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

theorem rowFamily_card_le_exp (n D V N : ℕ) {δ r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hn : n ≤ N) (hV : (V : ℝ) ≤ δ * N) :
    ((rowFamily n D V).card : ℝ) ≤ (2 * D + 1) *
      Real.exp ((N : ℝ) * (Real.log ((1 + r) / (1 - r)) - δ * Real.log r)) := by
  have hZ : 0 < (1 + r) / (1 - r) := div_pos (by linarith only [hr0]) (sub_pos.2 hr1)
  have hZ1 : 1 ≤ (1 + r) / (1 - r) := by
    apply (le_div_iff₀ (sub_pos.2 hr1)).2
    linarith only [hr0]
  have hlogZ := Real.log_nonneg hZ1
  have hlogr := Real.log_neg hr0 hr1
  have hexp : (n : ℝ) * Real.log ((1 + r) / (1 - r)) - (V : ℝ) * Real.log r ≤
      (N : ℝ) * (Real.log ((1 + r) / (1 - r)) - δ * Real.log r) := by
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
    have h1 := mul_le_mul_of_nonneg_right hn' hlogZ
    have h2 := mul_le_mul_of_nonpos_right hV hlogr.le
    nlinarith only [h1, h2]
  calc ((rowFamily n D V).card : ℝ)
      ≤ ((2 * D + 1 : ℝ) * ((1 + r) / (1 - r)) ^ n) / r ^ V :=
        (le_div_iff₀ (pow_pos hr0 _)).2 (rowFamily_card_mul_pow_le n D V hr0 hr1)
    _ = (2 * D + 1 : ℝ) * Real.exp
        ((n : ℝ) * Real.log ((1 + r) / (1 - r)) - (V : ℝ) * Real.log r) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hZ, Real.exp_log hr0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)

/-- For every prescribed positive decay rate, a sufficiently small positive
variation coefficient makes the row-count rate smaller than half of it. -/
theorem exists_small_row_rate {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < 1 ∧
      Real.log ((1 + r) / (1 - r)) - δ * Real.log r ≤ κ / 2 := by
  let r : ℝ := κ / (κ + 8)
  have hr0 : 0 < r := div_pos hκ (by linarith only [hκ])
  have hr1 : r < 1 := by dsimp [r]; apply (div_lt_one (by linarith only [hκ])).2; linarith
  have hl := Real.log_neg hr0 hr1
  let δ : ℝ := κ / (4 * -Real.log r)
  have hδ : 0 < δ := div_pos hκ (mul_pos (by norm_num) (neg_pos.2 hl))
  have hZ : 0 < (1 + r) / (1 - r) := div_pos (by linarith only [hr0]) (sub_pos.2 hr1)
  have hid : (1 + r) / (1 - r) - 1 = κ / 4 := by
    dsimp [r]
    field_simp
    ring
  have hlog : Real.log ((1 + r) / (1 - r)) ≤ κ / 4 := by
    simpa only [hid] using Real.log_le_sub_one_of_pos hZ
  have hδlog : δ * Real.log r = -(κ / 4) := by
    dsimp [δ]
    field_simp [ne_of_lt hl]
  refine ⟨δ, r, hδ, hr0, hr1, ?_⟩
  rw [hδlog]
  linarith only [hlog]

end AhlbergHoffman.Strict.R415.P4
