/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.Restricted
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The coordinate-path Chernoff bound with a growing clipping level -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem exp_le_chord {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x ≤ 1 + (exp 1 - 1) * x := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, exp_zero] at h
  linarith only [h]

theorem integral_exp_clip_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {M : ℝ≥0} (hM : 0 < M) :
    (∫ t : ℝ≥0, exp ((clipWeight M t : ℝ) / M) ∂F) ≤
      exp ((exp 1 - 1) * meanWeight F / M) := by
  have hMr : (0 : ℝ) < M := hM
  have hclip t : (clipWeight M t : ℝ) ≤ M := by
    rw [clipWeight_coe]
    exact_mod_cast min_le_right t M
  have hi : Integrable (fun t : ℝ≥0 => exp ((clipWeight M t : ℝ) / M)) F := by
    apply (integrable_const (exp 1)).mono'
      (((measurable_clipWeight M).coe_nnreal_real.div_const (M : ℝ)).exp.aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((div_le_one hMr).mpr (hclip t))
  have he : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
  calc
    _ ≤ ∫ t : ℝ≥0, 1 + (exp 1 - 1) * (t : ℝ) / M ∂F := by
      apply integral_mono hi ((integrable_const _).add ((hF.const_mul _).div_const _))
      intro t
      refine (exp_le_chord (div_nonneg (NNReal.coe_nonneg _) hMr.le)
        ((div_le_one hMr).mpr (hclip t))).trans ?_
      change 1 + (exp 1 - 1) * ((clipWeight M t : ℝ) / M) ≤ 1 + (exp 1 - 1) * (t : ℝ) / M
      apply add_le_add le_rfl
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (clipWeight_le M t)) hMr.le) he
    _ = 1 + (exp 1 - 1) * meanWeight F / M := by
      rw [integral_add (integrable_const _) ((hF.const_mul _).div_const _),
        integral_div, integral_const_mul]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, meanWeight]
    _ ≤ _ := by simpa only [add_comm] using add_one_le_exp ((exp 1 - 1) * meanWeight F / M)

theorem measure_clippedWalkCost_ge_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {M : ℝ≥0} (hM : 0 < M)
    {u v : ℤ × ℤ} (path : grid.Walk u v) (hp : path.IsPath) (s : ℝ) :
    P {ω | s ≤ clippedWalkCost ω M path} ≤
      ENNReal.ofReal (exp (-s / M + (exp 1 - 1) * meanWeight F * path.length / M)) := by
  let q : Config → CurvatureVariance.Config 1 := Bridge.configEquiv ∘ clipConfig M
  have hqm : Measurable q := Bridge.configEquiv.measurable.comp (measurable_clipConfig M)
  let Q := P.map q
  let ν := F.map (clipWeight M)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clipWeight M).aemeasurable).mpr inferInstance
  have hIID : CurvatureVariance.IsIIDWeights Q ν := by
    change CurvatureVariance.IsIIDWeights (P.map (Bridge.configEquiv ∘ clipConfig M)) ν
    rw [← Measure.map_map Bridge.configEquiv.measurable (measurable_clipConfig M)]
    exact (Bridge.isIIDWeights_map_iff _ _).mp (isIIDWeights_map_clipConfig hPF M)
  have hbound : ∀ᵐ y : ℝ≥0 ∂ν, (y : ℝ) ≤ M := by
    apply (ae_map_iff (measurable_clipWeight M).aemeasurable
      (measurableSet_le measurable_id.coe_nnreal_real measurable_const)).mpr
    exact ae_of_all _ fun t => by rw [clipWeight_coe]; exact_mod_cast min_le_right t M
  have hMr : (0 : ℝ) < M := hM
  have hExp := integrable_exp_of_bounded hbound (1 / (M : ℝ))
  have h := CurvatureVariance.Infra.FPP.IsIIDWeights.measure_le_walkCost_le hIID
    (Bridge.walkEquiv u v path) ((Bridge.isPath_walkEquiv path).mpr hp).isTrail.edges_nodup
    (one_div_pos.mpr hMr).le hExp s
  have hmean : (∫ t : ℝ≥0, exp ((1 / (M : ℝ)) * t) ∂ν) ≤
      exp ((exp 1 - 1) * meanWeight F / M) := by
    rw [integral_map (measurable_clipWeight M).aemeasurable (by fun_prop)]
    simpa only [one_div_mul_eq_div] using integral_exp_clip_le hF hM
  rw [Measure.map_apply hqm (measurableSet_le measurable_const
      (CurvatureVariance.Infra.FPP.measurable_walkCost_real _)),
    Bridge.length_walkEquiv] at h
  have hpre : q ⁻¹' {ω | s ≤ (CurvatureVariance.walkCost ω (Bridge.walkEquiv u v path) : ℝ)} =
      {ω | s ≤ clippedWalkCost ω M path} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, q, Function.comp_apply,
      Bridge.walkCost_walkEquiv, clippedWalkCost_eq]
  rw [hpre] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ exp (-(1 / (M : ℝ)) * s) * exp ((exp 1 - 1) * meanWeight F / M) ^ path.length :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le)
        hmean _) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

end AhlbergHoffman.Strict.MI
