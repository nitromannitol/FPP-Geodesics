/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.IntegratedTails
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Integrating a fourth-power tail to obtain the selected `1/T` estimate -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem lintegral_inv_sq_Ioi {T : ℝ} (hT : 0 < T) :
    (∫⁻ t in Ioi T, ENNReal.ofReal (1 / t ^ 2)) = ENNReal.ofReal (1 / T) := by
  have heq (t : ℝ) (ht : 0 < t) : 1 / t ^ 2 = t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le 2, Real.rpow_two, one_div]
  calc (∫⁻ t in Ioi T, ENNReal.ofReal (1 / t ^ 2))
      = ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [heq t (hT.trans ht)]
    _ = ENNReal.ofReal (1 / T) := by
      have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT
      rw [← ofReal_integral_eq_lintegral_ofReal hi]
      · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
        norm_num [Real.rpow_neg_one, one_div]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hT.trans ht).le _

theorem sqrt_fourth_power_envelope {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    Real.sqrt ((Real.toNNReal (A / t ^ 4) : ℝ≥0) : ℝ) = Real.sqrt A / t ^ 2 := by
  have ht4 : 0 ≤ t ^ 4 := by nlinarith only [sq_nonneg (t ^ 2)]
  rw [Real.coe_toNNReal _ (div_nonneg hA ht4),
    Real.sqrt_div hA, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]

theorem lintegral_sqrt_div_sq_Ioi {A T : ℝ} (hT : 0 < T) :
    (∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt A / t ^ 2)) = ENNReal.ofReal (Real.sqrt A / T) := by
  have heq (t : ℝ) : ENNReal.ofReal (Real.sqrt A / t ^ 2) =
      ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (1 / t ^ 2) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sq_Ioi hT,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

theorem fourth_power_tail_bracket {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) :
    ENNReal.ofReal T * ENNReal.ofReal (Real.sqrt (Real.toNNReal (A / T ^ 4) : ℝ)) +
      (∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt (Real.toNNReal (A / t ^ 4) : ℝ))) =
        ENNReal.ofReal (2 * Real.sqrt A / T) := by
  simp_rw [sqrt_fourth_power_envelope hA]
  rw [lintegral_sqrt_div_sq_Ioi hT, ← ENNReal.ofReal_mul hT.le,
    ← ENNReal.ofReal_add (mul_nonneg hT.le (div_nonneg (Real.sqrt_nonneg A) (sq_nonneg T)))
      (div_nonneg (Real.sqrt_nonneg A) hT.le)]
  congr 1
  field_simp
  ring

end AhlbergHoffman.Strict.R415.P4
