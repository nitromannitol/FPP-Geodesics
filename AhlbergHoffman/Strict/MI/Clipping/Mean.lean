/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.Moment

/-! # The expected clipping lift -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

theorem measurable_excessCost_selected {u v : ℤ × ℤ} {γ : Config → grid.Walk u v}
    (hγm : ∀ path, MeasurableSet {ω | γ ω = path}) (M : ℝ≥0) :
    Measurable (fun ω => excessCost M ω (γ ω)) := by
  let : MeasurableSpace (grid.Walk u v) := ⊤
  have hγ : Measurable γ := measurable_to_countable' hγm
  have hpair : Measurable (fun x : Config × grid.Walk u v => excessCost M x.1 x.2) := by
    apply measurable_from_prod_countable_left
    intro path
    exact (AhlbergHoffman.Shape.measurable_walkCost path).comp
      (measurable_pi_iff.mpr fun e => (measurable_pi_apply e).sub measurable_const)
  exact hpair.comp (measurable_id.prodMk hγ)

theorem integrable_clipped_passageTime {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (M : ℝ≥0∞) (u v : ℤ × ℤ) :
    Integrable (fun ω => (passageTime (clipConfig M ω) u v : ℝ)) P := by
  apply (integrable_passageTime hPF hF u v).mono'
    ((AhlbergHoffman.Shape.measurable_passageTime_real u v).comp
      (measurable_clipConfig M)).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    change ‖(passageTime (clipConfig M ω) u v : ℝ)‖ ≤ (passageTime ω u v : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (passageTime_mono (fun e => clipWeight_le M (ω e)) u v)

theorem meanPassageTime_sub_clipped_nonneg {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (M : ℝ≥0∞) (z : ℤ × ℤ) :
    0 ≤ meanPassageTime P z - meanClippedPassageTime P M z := by
  apply sub_nonneg.mpr
  exact integral_mono (integrable_clipped_passageTime hPF hF M 0 z)
    (integrable_passageTime hPF hF 0 z) fun ω =>
      NNReal.coe_le_coe.mpr (passageTime_mono (fun e => clipWeight_le M (ω e)) 0 z)

/-- The quantitative expected lift, with the mean-length coefficient exposed. -/
theorem clipping_mean_bounds {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {M : ℝ≥0} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (hcoerc : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ cheapPathEvent M ε n)
    {z : ℤ × ℤ} {γ : Config → grid.Walk 0 z}
    (hγm : ∀ path, MeasurableSet {ω | γ ω = path})
    (hγsel : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω))
    {A : ℝ} (hA : 0 ≤ A) (hlen : ∫⁻ ω, ((γ ω).length : ℝ≥0∞) ∂P ≤ ENNReal.ofReal A) :
    Integrable (fun ω => (excessCost M ω (γ ω) : ℝ)) P ∧
      (∫ ω, (excessCost M ω (γ ω) : ℝ) ∂P) ≤
        (∫ t : ℝ≥0, (t : ℝ) ^ p ∂F) * (M : ℝ) ^ (1 - p) * A ∧
      0 ≤ meanPassageTime P z - meanClippedPassageTime P M z ∧
      meanPassageTime P z - meanClippedPassageTime P M z ≤
        (∫ t : ℝ≥0, (t : ℝ) ^ p ∂F) * (M : ℝ) ^ (1 - p) * A := by
  let B : ℝ := (∫ t : ℝ≥0, (t : ℝ) ^ p ∂F) * (M : ℝ) ^ (1 - p) * A
  have hK : 0 ≤ ∫ t : ℝ≥0, (t : ℝ) ^ p ∂F :=
    integral_nonneg fun t => Real.rpow_nonneg t.coe_nonneg _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg M.coe_nonneg _)) hA
  have hlin : ∫⁻ ω, (excessCost M ω (γ ω) : ℝ≥0∞) ∂P ≤ ENNReal.ofReal B := by
    refine (lintegral_excessCost_le hPF hε hcoerc hγsel).trans ?_
    calc
      _ ≤ ENNReal.ofReal ((∫ t : ℝ≥0, (t : ℝ) ^ p ∂F) * (M : ℝ) ^ (1 - p)) *
          ENNReal.ofReal A := mul_le_mul' (lintegral_excess_weight_le hM hp hMoment) hlen
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg M.coe_nonneg _))).symm
  have hi : Integrable (fun ω => (excessCost M ω (γ ω) : ℝ)) P := by
    refine ⟨(measurable_excessCost_selected hγm M).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofNNReal]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hEZ : (∫ ω, (excessCost M ω (γ ω) : ℝ) ∂P) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB]
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    simpa only [ENNReal.ofReal_coe_nnreal] using hlin
  have hF := integrable_weight_of_moment hp hMoment
  refine ⟨hi, hEZ, meanPassageTime_sub_clipped_nonneg hPF hF M z, ?_⟩
  have hT : meanPassageTime P z ≤ meanClippedPassageTime P M z +
      ∫ ω, (excessCost M ω (γ ω) : ℝ) ∂P := by
    rw [meanPassageTime, meanClippedPassageTime, ← integral_add
      (integrable_clipped_passageTime hPF hF M 0 z) hi]
    exact integral_mono_ae (integrable_passageTime hPF hF 0 z)
      ((integrable_clipped_passageTime hPF hF M 0 z).add hi)
      (hγsel.mono fun ω hω => (passageTime_clipping_lift hω).2)
  linarith only [hT, hEZ]

end AhlbergHoffman.Strict.MI
