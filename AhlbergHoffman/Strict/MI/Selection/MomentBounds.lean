/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Competitor
public import Mathlib.Probability.Moments.Variance
import AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment

/-! # Moment bounds for clipped coordinate weights -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- The source moment, expressed as an integrable real-valued power. -/
theorem integrable_weight_rpow {F : Measure ℝ≥0} {p : ℝ} (hp : 0 ≤ p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    Integrable (fun t : ℝ≥0 => (t : ℝ) ^ p) F := by
  change Integrable (fun t : ℝ≥0 => ((t ^ p : ℝ≥0) : ℝ)) F
  have hm : Measurable (fun t : ℝ≥0 => t ^ p) := by fun_prop
  refine ⟨hm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofNNReal]
  simpa only [ENNReal.coe_rpow_of_nonneg _ hp] using hMoment

/-- Clipping gives the precise second-moment estimate needed by Chebyshev. -/
theorem min_sq_le_rpow_mul {x t p : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hp : 0 < p) (hp₂ : p ≤ 2) :
    (min x t) ^ 2 ≤ t ^ (2 - p) * x ^ p := by
  have ha : 0 ≤ min x t := le_min hx ht.le
  by_cases ha0 : min x t = 0
  · rw [ha0, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hx _)
  · have hapos : 0 < min x t := lt_of_le_of_ne ha (Ne.symm ha0)
    calc
      (min x t) ^ 2 = (min x t) ^ ((2 - p) + p) := by
        rw [sub_add_cancel, Real.rpow_two]
      _ = (min x t) ^ (2 - p) * (min x t) ^ p := Real.rpow_add hapos _ _
      _ ≤ t ^ (2 - p) * x ^ p := mul_le_mul
        (Real.rpow_le_rpow ha (min_le_right _ _) (sub_nonneg.mpr hp₂))
        (Real.rpow_le_rpow ha (min_le_left _ _) hp.le)
        (Real.rpow_nonneg ha _) (Real.rpow_nonneg ht.le _)

/-- A clipped weight has a finite second moment solely because it is bounded. -/
theorem memLp_min_weight {F : Measure ℝ≥0} [IsFiniteMeasure F] {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun u : ℝ≥0 => min (u : ℝ) t) 2 F := by
  refine (memLp_const t).mono
    (measurable_id.coe_nnreal_real.min measurable_const).aestronglyMeasurable ?_
  exact ae_of_all _ fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min u.coe_nonneg ht),
      Real.norm_eq_abs, abs_of_nonneg ht]
    exact min_le_right _ _

theorem integral_min_weight_sq_le {F : Measure ℝ≥0} [IsFiniteMeasure F] {t p : ℝ}
    (ht : 0 < t) (hp : 0 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞) :
    (∫ u : ℝ≥0, (min (u : ℝ) t) ^ 2 ∂F) ≤
      t ^ (2 - p) * ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F := by
  rw [← integral_const_mul]
  exact integral_mono (memLp_min_weight ht.le).integrable_sq
    ((integrable_weight_rpow hp.le hMoment).const_mul _) fun u =>
      min_sq_le_rpow_mul u.coe_nonneg ht hp hp₂

end AhlbergHoffman.Strict.MI
