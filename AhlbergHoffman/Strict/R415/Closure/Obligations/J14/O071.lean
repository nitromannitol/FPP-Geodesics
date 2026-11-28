/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P004
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.LinkMoments
public import AhlbergHoffman.Strict.R415.Closure.Ports.P016
public import AhlbergHoffman.Strict.R415.Closure.Ports.P018
public import AhlbergHoffman.Strict.R415.Closure.Ports.P020
public import AhlbergHoffman.Strict.R415.Closure.Ports.P025
public import AhlbergHoffman.Strict.R415.Closure.Ports.P024
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P027
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseImprovement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `link_moments_uniform` (uniform moment bounds for the links). -/
theorem link_moments_uniform_obligation
    (_hI7 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields)
    (_hI9 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound)
    (_hAddedP004 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integral_phasedGauge)
    (hAddedP016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedX)
    (hAddedP018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX)
    (_hAddedP020 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_X_primaryLink)
    (_hAddedP025 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exists_uniform_phasedNegativeMean)
    (hAddedP024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le)
    (_hAddedO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hAddedP027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison)
    (_hAddedI1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison)
    (_hAddedI2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound)
    (_hAddedI3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse)
    (_hAddedI4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound)
    (_hAddedI6 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (hBridgeI24 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq)
    (hBridgeI25 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ)),
  AhlbergHoffman.Strict.R415.Integrator.UniformBounds
    fun
      (x :
        AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
          (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Integrator.withThreshold
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.plan x)) =>
    AhlbergHoffman.Strict.R415.Integrator.LabelComparisons (F := F)
        (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) ∧
      AhlbergHoffman.Strict.R415.Integrator.LinkMoments (F := F)
        (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric
  refine ⟨(orderedData hPF hp hMoment hμ).schedule.threshold, fun t I hd hl => ?_⟩
  have hside : Improvement.Side I :=
    Proofs.PilotAssembly.side_of_ordered hPF hp hMoment hμ hnumeric.2.2.2.1 I hd hl
  have hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ) :=
    hnumeric.2.2.2.2.1 (Proofs.PilotAssembly.orderedRun hPF hp hMoment hμ I hd hl)
  obtain ⟨hH66', hC100', -⟩ := hnumeric.2.2.1 I.f I.request
  have hH66 : I.plan.H = 66 := hH66'
  have hC100 : I.plan.Cnet = 100 := hC100'
  have hbud := hnumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2 I.f I.request
  refine ⟨Proofs.PilotAudited.labelComparisons_fieldsAt hPF hp hMoment hμ I hside, ?_⟩
  refine Proofs.PilotAudited.linkMoments_fieldsAt hPF hp hMoment hμ I hside
    ((hBridgeI24 hPF hp hMoment hμ _ I hside 0).mono fun ω h => (h 0 0).2.2.2.2.2.2.1)
    (fun a => hAddedP016 hPF hp hMoment hμ I a 0)
    (fun o => (hBridgeI25 hPF hp hMoment hμ _ I o 0).1)
    (fun o => (hBridgeI25 hPF hp hMoment hμ _ I o 0).2.1)
    (fun a => hAddedP018 hPF hp hMoment hμ I a 0) (CN := phasedNegativeConstant 66)
    (fun a => ?_) hH66' hC100' hbud.1 hbud.2.2.2.2.2.2.1
  have h := hAddedP024 hPF hp hMoment hμ I hside.local_side.divisible hfine hH66.ge a
  rwa [hH66] at h

/-- Discharge the previously listed source lemmas. -/
theorem link_moments_uniform :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ)),
  AhlbergHoffman.Strict.R415.Integrator.UniformBounds
    fun
      (x :
        AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
          (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Integrator.withThreshold
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.plan x)) =>
    AhlbergHoffman.Strict.R415.Integrator.LabelComparisons (F := F)
        (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) ∧
      AhlbergHoffman.Strict.R415.Integrator.LinkMoments (F := F)
        (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) :=
  link_moments_uniform_obligation @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound @AhlbergHoffman.Strict.R415.Closure.integral_phasedGauge @AhlbergHoffman.Strict.R415.Closure.measurable_phasedX @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX @AhlbergHoffman.Strict.R415.Closure.phased_X_primaryLink @AhlbergHoffman.Strict.R415.Closure.exists_uniform_phasedNegativeMean @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields

end AhlbergHoffman.Strict.R415.Closure
