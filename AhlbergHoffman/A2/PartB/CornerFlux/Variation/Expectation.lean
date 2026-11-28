/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Coefficients
public import AhlbergHoffman.A2.Shape.Moments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The integrable bound for the variation length -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The random weighted passage-time budget. -/
noncomputable def passageTimeBudget (ω : Config) : ℝ :=
  ∑' e : EdgeIndex, edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)

/-- Tonelli gives an integrable budget with the exact expected value. -/
theorem integrable_passageTimeBudget (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) : Integrable passageTimeBudget P ∧
      (∫ ω, passageTimeBudget ω ∂P) =
        ∑' e : EdgeIndex, edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P := by
  let F : EdgeIndex → Config → ℝ := fun e ω =>
    edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)
  have hFm (e : EdgeIndex) : Measurable (F e) :=
    measurable_const.mul (Shape.measurable_passageTime_real e.1 (edgeHead e))
  have hFi (e : EdgeIndex) : Integrable (F e) P :=
    (integrable_passageTime_of_moment hP.moment e.1 (edgeHead e)).const_mul (edgeCoeff e)
  have hFnn (e : EdgeIndex) (ω : Config) : 0 ≤ F e ω :=
    mul_nonneg (le_of_lt (edgeCoeff_pos e)) (NNReal.coe_nonneg _)
  have hsum : Summable (fun e => ∫ ω, ‖F e ω‖ ∂P) := by
    simp_rw [Real.norm_of_nonneg (hFnn _ _)]
    change Summable (fun e => ∫ ω, edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ) ∂P)
    simp_rw [integral_const_mul]
    exact summable_edgeCoeff_integral_passageTime hP.ergodic.1
  have hfin : (∑' e, ∫⁻ ω, ‖F e ω‖ₑ ∂P) ≠ ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hFi _)]
    exact hsum.tsum_ofReal_ne_top
  have hbudget : Integrable (fun ω => ∑' e, F e ω) P := by
    refine ⟨(Measurable.tsum hFm).aestronglyMeasurable, ?_⟩
    apply lt_of_le_of_lt _ hfin.lt_top
    calc
      ∫⁻ ω, ‖∑' e, F e ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' e, ‖F e ω‖ₑ ∂P :=
        lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
      _ = ∑' e, ∫⁻ ω, ‖F e ω‖ₑ ∂P :=
        lintegral_tsum (fun e => (hFm e).enorm.aemeasurable)
  refine ⟨hbudget, ?_⟩
  change (∫ ω, ∑' e, F e ω ∂P) = _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  simp only [F, integral_const_mul]

/-- The budget also proves pointwise convergence of the weighted passage-time series a.s. -/
theorem ae_summable_edgeCoeff_passageTime (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Summable (fun e : EdgeIndex =>
      edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)) := by
  let F : EdgeIndex → Config → ℝ := fun e ω =>
    edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)
  have hFm (e : EdgeIndex) : Measurable (F e) :=
    measurable_const.mul (Shape.measurable_passageTime_real e.1 (edgeHead e))
  have hFi (e : EdgeIndex) : Integrable (F e) P :=
    (integrable_passageTime_of_moment hP.moment e.1 (edgeHead e)).const_mul (edgeCoeff e)
  have hsum : Summable (fun e => ∫ ω, F e ω ∂P) := by
    change Summable (fun e => ∫ ω, edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ) ∂P)
    simp_rw [integral_const_mul]
    exact summable_edgeCoeff_integral_passageTime hP.ergodic.1
  have hfin : (∫⁻ ω, ∑' e, ENNReal.ofReal (F e ω) ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun e => (hFm e).ennreal_ofReal.aemeasurable)]
    have he (e : EdgeIndex) : (∫⁻ ω, ENNReal.ofReal (F e ω) ∂P) =
        ENNReal.ofReal (∫ ω, F e ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hFi e)
        (Filter.Eventually.of_forall (fun _ => mul_nonneg
          (le_of_lt (edgeCoeff_pos e)) (NNReal.coe_nonneg _)))).symm
    simp_rw [he]
    exact hsum.tsum_ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum
    (fun e => (hFm e).ennreal_ofReal.aemeasurable)) hfin
  filter_upwards [hae] with ω hω
  have hnn : ∀ e, 0 ≤ F e ω := fun e => mul_nonneg
    (le_of_lt (edgeCoeff_pos e)) (NNReal.coe_nonneg _)
  simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hω.ne

end AhlbergHoffman.A2.PartB.CornerFlux
