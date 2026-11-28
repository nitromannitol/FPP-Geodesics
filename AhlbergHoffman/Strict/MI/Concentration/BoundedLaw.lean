/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Infra.FPP.MinCostTails

/-! # Uniform entropy constants for bounded weights -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Entropy

theorem integrable_exp_of_bounded {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {M : ℝ} (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M) (θ : ℝ) :
    Integrable (fun y : ℝ≥0 => exp (θ * y)) F := by
  apply (integrable_const (exp (max θ 0 * M))).mono' (by fun_prop)
  filter_upwards [hbound] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  calc θ * y ≤ max θ 0 * y := mul_le_mul_of_nonneg_right (le_max_left _ _) y.coe_nonneg
    _ ≤ max θ 0 * M := mul_le_mul_of_nonneg_left hy (le_max_right _ _)

theorem sqExpConst_le_of_bounded {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {M : ℝ} (hM : 0 < M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M) :
    sqExpConst F (2 / M) ≤ exp 1 * M ^ 2 := by
  have hi := integrable_sq_mul_exp_half (div_pos (by norm_num) hM)
    (integrable_exp_of_bounded hbound (2 / M))
  calc
    sqExpConst F (2 / M) ≤ ∫ _ : ℝ≥0, exp 1 * M ^ 2 ∂F := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hbound] with y hy
      have hexp : exp (2 / M / 2 * y) ≤ exp 1 := by
        apply exp_le_exp.mpr
        have : 2 / M / 2 * y = (y : ℝ) / M := by ring
        rw [this, div_le_one hM]
        exact hy
      have hsq : (y : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ y.coe_nonneg hy 2
      exact (mul_le_mul hsq hexp (exp_pos _).le (sq_nonneg M)).trans_eq (mul_comm _ _)
    _ = _ := by simp

/-- The entropy bound has a numerical coefficient times `L M²`, with no atomlessness. -/
theorem eentropy_exp_minCost_bounded {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {M : ℝ} (hM : 0 < M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M)
    {𝓕 : Finset (Finset (CurvatureVariance.Edge 1))} {h𝓕 : 𝓕.Nonempty}
    {L : ℕ} (hL : ∀ S ∈ 𝓕, S.card ≤ L) {θ : ℝ} (hθ : θ ≤ 1 / M) :
    eentropy (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F)
      (fun ω => exp (θ * minCost 𝓕 h𝓕 ω)) ≤
      ENNReal.ofReal ((exp 1 * L * M ^ 2) * θ ^ 2 *
        mgf (minCost 𝓕 h𝓕) (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F) θ) := by
  have hα : 0 < 2 / M := div_pos (by norm_num) hM
  have hrate : θ ≤ (2 / M) / 2 := by
    have heq : (2 / M) / 2 = 1 / M := by ring
    rwa [heq]
  refine (eentropy_exp_minCost_le hα (integrable_exp_of_bounded hbound (2 / M)) hL hrate).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hB := sqExpConst_le_of_bounded hM hbound
  have hn : 0 ≤ θ ^ 2 * L *
      mgf (minCost 𝓕 h𝓕) (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F) θ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) mgf_nonneg
  calc
    _ = sqExpConst F (2 / M) * (θ ^ 2 * L *
        mgf (minCost 𝓕 h𝓕) (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F) θ) := by ring
    _ ≤ (exp 1 * M ^ 2) * (θ ^ 2 * L *
        mgf (minCost 𝓕 h𝓕) (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F) θ) :=
      mul_le_mul_of_nonneg_right hB hn
    _ = _ := by ring

end AhlbergHoffman.Strict.MI
