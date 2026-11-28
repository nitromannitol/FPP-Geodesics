/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.BoundedLaw

/-! # Bounded finite-family concentration -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

theorem mgf_minCost_bounded {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {M : ℝ} (hM : 0 < M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M)
    {𝓕 : Finset (Finset (CurvatureVariance.Edge 1))} {h𝓕 : 𝓕.Nonempty}
    {L : ℕ} (hL : ∀ S ∈ 𝓕, S.card ≤ L) {θ : ℝ} (hθ : θ ≤ 1 / M) :
    mgf (fun ω => minCost 𝓕 h𝓕 ω -
      ∫ ω', minCost 𝓕 h𝓕 ω' ∂Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F)
      (Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F) θ ≤
        exp ((exp 1 * L * M ^ 2) * θ ^ 2) := by
  have hA : 0 ≤ exp 1 * L * M ^ 2 := by positivity
  have hExp := integrable_exp_of_bounded hbound (2 / M)
  have hrate : 1 / M < 2 / M := div_lt_div_of_pos_right (by norm_num) hM
  by_cases hθ0 : θ ≤ 0
  · exact mgf_sub_integral_le_of_eentropy_le_neg (θ₀ := -θ) hA measurable_minCost
      (fun x hx => Iio_subset_interior_integrableExpSet hExp
        (hx.2.trans_lt ((one_div_pos.mpr hM).trans hrate)))
      (fun x hx => eentropy_exp_minCost_bounded hM hbound hL
        (hx.2.le.trans (one_div_pos.mpr hM).le)) θ ⟨by linarith, hθ0⟩
  · exact mgf_sub_integral_le_of_eentropy_le (θ₀ := 1 / M) hA measurable_minCost
      (fun x hx => Iio_subset_interior_integrableExpSet hExp (hx.2.trans_lt hrate))
      (fun x hx => eentropy_exp_minCost_bounded hM hbound hL hx.2) θ ⟨(not_le.mp hθ0).le, hθ⟩

theorem bounded_concentration_exponent {L M t : ℝ} (hL : 0 < L) (hM : 0 < M) (ht : 0 < t) :
    t ^ 2 / ((4 * exp 1) * (L * M ^ 2 + M * t)) ≤
      min (t ^ 2 / (4 * (exp 1 * L * M ^ 2))) ((1 / M) * t / 2) := by
  have he : 1 ≤ exp 1 := by simpa only [exp_zero] using exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
  have ha : 0 < 4 * (exp 1 * L * M ^ 2) := by positivity
  have hd : 0 < (4 * exp 1) * (L * M ^ 2 + M * t) := by positivity
  apply le_min
  · apply div_le_div_of_nonneg_left (sq_nonneg _) ha
    nlinarith only [mul_nonneg (exp_pos 1).le (mul_nonneg hM.le ht.le)]
  · have hden : 2 * M * t ≤ (4 * exp 1) * (L * M ^ 2 + M * t) := by
      have ha0 : 0 ≤ exp 1 * (L * M ^ 2) := by positivity
      have hb0 : 0 ≤ (exp 1 - 1) * (M * t) := mul_nonneg (sub_nonneg.mpr he) (by positivity)
      nlinarith only [ha0, hb0, mul_nonneg hM.le ht.le]
    calc
      _ ≤ t ^ 2 / (2 * M * t) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = (1 / M) * t / 2 := by field_simp

/-- The source concentration bound with the numerical constant `C_* = 4 exp(1)`.
Finite edge sets are the costs of self-avoiding paths, so ties and atoms are allowed. -/
theorem measure_abs_minCost_sub_gt_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (CurvatureVariance.Config 1)} (hPF : CurvatureVariance.IsIIDWeights P F)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M)
    (𝓕 : Finset (Finset (CurvatureVariance.Edge 1))) (h𝓕 : 𝓕.Nonempty)
    {L : ℕ} (hLpos : 0 < L) (hL : ∀ S ∈ 𝓕, S.card ≤ L) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |minCost 𝓕 h𝓕 ω - ∫ ω', minCost 𝓕 h𝓕 ω' ∂P|} ≤
      ENNReal.ofReal (2 * exp (-(t ^ 2 / ((4 * exp 1) * (L * M ^ 2 + M * t))))) := by
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hPF]
  let Q := Measure.infinitePi fun _ : CurvatureVariance.Edge 1 => F
  let Z := minCost 𝓕 h𝓕
  let A := exp 1 * L * M ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hExp := integrable_exp_of_bounded hbound (2 / M)
  have hrate : 1 / M ≤ 2 / M := div_le_div_of_nonneg_right (by norm_num) hM.le
  have hlo := measure_le_integral_sub_of_mgf_le (P := Q) (Z := Z) hA
    (fun θ hθ => integrable_exp_mul_minCost hExp (hθ.trans (by positivity : 0 ≤ 2 / M)))
    (fun θ hθ => mgf_minCost_bounded hM hbound hL (hθ.trans (one_div_pos.mpr hM).le)) ht.le
  have hup := measure_integral_add_le_of_mgf_le (P := Q) (Z := Z) hA (one_div_pos.mpr hM)
    (fun θ hθ => integrable_exp_mul_minCost hExp (hθ.2.trans hrate))
    (fun θ hθ => mgf_minCost_bounded hM hbound hL hθ.2) ht.le
  have hexp := bounded_concentration_exponent (L := (L : ℝ)) (M := M) (t := t)
    (by exact_mod_cast hLpos) hM ht
  have hsub : {ω | t < |Z ω - ∫ ω', Z ω' ∂Q|} ⊆
      {ω | Z ω ≤ (∫ ω', Z ω' ∂Q) - t} ∪ {ω | (∫ ω', Z ω' ∂Q) + t ≤ Z ω} := by
    intro ω hω
    change t < |Z ω - ∫ ω', Z ω' ∂Q| at hω
    rcases lt_abs.mp hω with h | h
    · right; change (∫ ω', Z ω' ∂Q) + t ≤ Z ω; linarith only [h]
    · left; change Z ω ≤ (∫ ω', Z ω' ∂Q) - t; linarith only [h]
  calc
    _ ≤ Q ({ω | Z ω ≤ (∫ ω', Z ω' ∂Q) - t} ∪ {ω | (∫ ω', Z ω' ∂Q) + t ≤ Z ω}) :=
      measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (exp (-(t ^ 2 / (4 * A)))) +
        ENNReal.ofReal (exp (-min (t ^ 2 / (4 * A)) ((1 / M) * t / 2))) := add_le_add hlo hup
    _ ≤ ENNReal.ofReal (exp (-(t ^ 2 / ((4 * exp 1) * (L * M ^ 2 + M * t))))) +
        ENNReal.ofReal (exp (-(t ^ 2 / ((4 * exp 1) * (L * M ^ 2 + M * t))))) := by
      apply add_le_add
      · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (hexp.trans (min_le_left _ _))))
      · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg hexp))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

end AhlbergHoffman.Strict.MI
