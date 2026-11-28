/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.Excess

/-! # The moment rate for the excess -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem excess_le_rpow_mul {x M p : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hp : 1 < p) :
    max (x - M) 0 ≤ x ^ p * M ^ (1 - p) := by
  by_cases h : x ≤ M
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hM.le _)
  · have hxpos : 0 < x := hM.trans (not_le.mp h)
    calc max (x - M) 0 = x - M := max_eq_left (sub_nonneg.mpr (not_le.mp h).le)
      _ ≤ x := sub_le_self _ hM.le
      _ = x ^ p * x ^ (1 - p) := by
        rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM (not_le.mp h).le (by linarith only [hp]))
        (Real.rpow_nonneg hx _)

theorem lintegral_excess_weight_le {F : Measure ℝ≥0} {M : ℝ≥0} (hM : 0 < M)
    {p : ℝ} (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    ∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F ≤
      ENNReal.ofReal ((∫ t : ℝ≥0, (t : ℝ) ^ p ∂F) * (M : ℝ) ^ (1 - p)) := by
  have hMr : (0 : ℝ) < M := hM
  have hi := (integrable_weight_rpow (zero_lt_one.trans hp).le hMoment).mul_const
    ((M : ℝ) ^ (1 - p))
  have h0 : ∀ᵐ t : ℝ≥0 ∂F, 0 ≤ (t : ℝ) ^ p * (M : ℝ) ^ (1 - p) :=
    ae_of_all _ fun t => mul_nonneg (Real.rpow_nonneg t.coe_nonneg _) (Real.rpow_nonneg M.coe_nonneg _)
  calc
    _ ≤ ∫⁻ t : ℝ≥0, ENNReal.ofReal ((t : ℝ) ^ p * (M : ℝ) ^ (1 - p)) ∂F :=
      lintegral_mono fun t => by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub_def]
        exact ENNReal.ofReal_le_ofReal (excess_le_rpow_mul t.coe_nonneg hMr hp)
    _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hi h0, integral_mul_const]

end AhlbergHoffman.Strict.MI
