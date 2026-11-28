/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.PosteriorAux
public import AhlbergHoffman.Bigeo.Part2.TripleLawAux

/-!
# Posterior identities for the perturbation setup

The scalar identities are specialized to the height-dependent raise probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem posterior_measurable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (e : Edge) :
    Measurable (S.postProb P e) := by
  unfold PertSetup.postProb
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem posterior_bounds {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (e : Edge) (t : ℝ≥0) : 0 ≤ S.postProb P e t ∧ S.postProb P e t ≤ 1 := by
  have := tv_edgeLaw_probability P
  have hb : 0 < S.pb P := ENNReal.toReal_pos
    (tv_upper_mass_ne_zero (edgeLaw P) hab) (measure_ne_top _ _)
  have hd := tv_delta_pos S hη (S.height e)
  unfold PertSetup.postProb
  split_ifs
  · exact ⟨div_nonneg hd.le (add_pos hb hd).le,
      (div_le_one (add_pos hb hd)).2 (le_add_of_nonneg_left hb.le)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem posterior_coordinate_success {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (e : Edge) (T : Set ℝ≥0) (hT : MeasurableSet T) :
    (∫⁻ t in tv_raise S.a₀ (S.δ (S.height e) / S.pa P) ⁻¹' T,
      {t | t.1 ≤ S.a₀ ∧ t.2.1 ≤ S.δ (S.height e) / S.pa P}.indicator
        (fun _ => (1 : ℝ≥0∞)) t ∂tripleFactor P S.b₀) =
    ∫⁻ t in tv_raise S.a₀ (S.δ (S.height e) / S.pa P) ⁻¹' T,
      ENNReal.ofReal (S.postProb P e (tv_raise S.a₀ (S.δ (S.height e) / S.pa P) t))
        ∂tripleFactor P S.b₀ := by
  have := tv_edgeLaw_probability P
  have hpa : S.pa P ≠ 0 := ne_of_gt
    (ENNReal.toReal_pos (ne_of_gt hab.2.1) (measure_ne_top _ _))
  have hc := tv_raise_probability_bounds S P hab hη hδ (S.height e)
  exact posterior_success_integral (edgeLaw P) S.a₀ S.b₀ hab.1
    (tv_upper_mass_ne_zero _ hab) _ _ hc.1 (hc.2.trans (by norm_num))
    (tv_delta_pos S hη _).le (div_mul_cancel₀ _ hpa) T hT

theorem posterior_coordinate_failure {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (e : Edge) (T : Set ℝ≥0) (hT : MeasurableSet T) :
    (∫⁻ t in tv_raise S.a₀ (S.δ (S.height e) / S.pa P) ⁻¹' T,
      {t | t.1 ≤ S.a₀ ∧ t.2.1 ≤ S.δ (S.height e) / S.pa P}ᶜ.indicator
        (fun _ => (1 : ℝ≥0∞)) t ∂tripleFactor P S.b₀) =
    ∫⁻ t in tv_raise S.a₀ (S.δ (S.height e) / S.pa P) ⁻¹' T,
      ENNReal.ofReal (1 - S.postProb P e (tv_raise S.a₀ (S.δ (S.height e) / S.pa P) t))
        ∂tripleFactor P S.b₀ := by
  have := isProbabilityMeasure_tripleFactor hab
  apply posterior_complement_integral (tripleFactor P S.b₀)
    {t | t.1 ≤ S.a₀ ∧ t.2.1 ≤ S.δ (S.height e) / S.pa P}
    _ ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const))
    (fun t => S.postProb P e (tv_raise S.a₀ (S.δ (S.height e) / S.pa P) t))
    ((posterior_measurable S P e).comp (tv_raise_measurable _ _))
    (fun t => (posterior_bounds S P hab hη e _).1)
    (fun t => (posterior_bounds S P hab hη e _).2)
  exact posterior_coordinate_success S P hab hη hδ e T hT

end AhlbergHoffman.Bigeo.Part2
