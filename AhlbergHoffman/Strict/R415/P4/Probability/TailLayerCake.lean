/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # The strict-threshold tail decomposition at an arbitrary nonnegative cap -/

public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem strict_tail_layercake (u : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    (if T < (u : ℝ) then (u : ℝ≥0∞) else 0) =
      ENNReal.ofReal T * (if T < (u : ℝ) then 1 else 0) +
        ∫⁻ t in Ioi T, (if t < (u : ℝ) then (1 : ℝ≥0∞) else 0) := by
  have hfun : (fun t : ℝ => if t < (u : ℝ) then (1 : ℝ≥0∞) else 0) =
      (Iio (u : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
  have hvol : (∫⁻ t in Ioi T, (if t < (u : ℝ) then (1 : ℝ≥0∞) else 0)) =
      ENNReal.ofReal ((u : ℝ) - T) := by
    rw [hfun, lintegral_indicator_const measurableSet_Iio, one_mul,
      Measure.restrict_apply measurableSet_Iio]
    have hi : Iio (u : ℝ) ∩ Ioi T = Ioo T (u : ℝ) := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
    rw [hi, Real.volume_Ioo]
  rw [hvol]
  by_cases h : T < (u : ℝ)
  · rw [ite_eq_left h, ite_eq_left h, mul_one,
      ← ENNReal.ofReal_add hT (sub_nonneg.2 h.le)]
    rw [show T + ((u : ℝ) - T) = (u : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add]
    exact (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (le_of_not_gt h))).symm

end AhlbergHoffman.Strict.R415.P4
