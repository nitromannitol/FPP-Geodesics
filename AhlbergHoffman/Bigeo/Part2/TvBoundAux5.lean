/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux3

/-!
# Summability of the height weights in the perturbation estimate

The logarithmic series is proved by Cauchy condensation and comparison with the square series.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_summable_log_series :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ^ 2)) := by
  let f : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ^ 2)
  have hn (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hl (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hm : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    apply one_div_le_one_div_of_le (mul_pos (by positivity) (sq_pos_of_pos (hl m)))
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    exact mul_le_mul hmn' (pow_le_pow_left₀ (hl m).le
      (Real.log_le_log (by positivity) hmn') 2) (sq_nonneg _) (by positivity)
  apply (summable_condensed_iff_of_nonneg hn hm).1
  have hsq : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  apply (hsq.mul_left (1 / Real.log 2 ^ 2)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) _
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ k + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hp (by linarith)
  have hlp : 0 < Real.log ((2 : ℝ) ^ k + 2) := by
    exact lt_of_lt_of_le (mul_pos hk0 hlog2) hlog
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (hn _))]
  dsimp only [f]
  rw [hcast]
  calc
    (2 : ℝ) ^ k * (1 / (((2 : ℝ) ^ k + 2) * Real.log ((2 : ℝ) ^ k + 2) ^ 2)) =
        ((2 : ℝ) ^ k / ((2 : ℝ) ^ k + 2)) / Real.log ((2 : ℝ) ^ k + 2) ^ 2 := by
      simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
      ring
    _ ≤ 1 / Real.log ((2 : ℝ) ^ k + 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (div_le_one (by positivity)).2 (by linarith)
    _ ≤ 1 / ((k : ℝ) * Real.log 2) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hk0 hlog2))
        (pow_le_pow_left₀ (mul_pos hk0 hlog2).le hlog 2)
    _ = (1 / Real.log 2 ^ 2) * (1 / (k : ℝ) ^ 2) := by ring

theorem tv_summable_height_weights (H : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + H + 1) /
      (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2)) := by
  apply (tv_summable_log_series.mul_left ((H : ℝ) + 1)).of_nonneg_of_le
  · intro n; positivity
  · intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hH : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    have hx : (n : ℝ) + 2 ≠ 0 := by positivity
    calc
      _ ≤ (((H : ℝ) + 1) * ((n : ℝ) + 2)) /
          (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [hn, hH, mul_nonneg hn hH]
      _ = _ := by field_simp

end AhlbergHoffman.Bigeo.Part2
