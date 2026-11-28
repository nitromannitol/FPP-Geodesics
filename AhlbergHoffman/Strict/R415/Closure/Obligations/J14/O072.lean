/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O068
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O070
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O071
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Ports.P018
public import AhlbergHoffman.Strict.R415.Closure.Ports.P024
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P027
public import AhlbergHoffman.Strict.R415.Closure.Ports.C001
public import AhlbergHoffman.Strict.R415.Closure.Ports.P028
public import AhlbergHoffman.Strict.R415.Closure.Ports.P029
public import AhlbergHoffman.Strict.R415.Closure.Ports.P030
public import AhlbergHoffman.Strict.R415.Closure.Ports.P031
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseImprovement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Primary
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `primary_estimates_assembly` (assembly of the primary estimates). -/
theorem primary_estimates_assembly_obligation
    (_hI8 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.error_bound)
    (_hI10 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_bound)
    (_hI14 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionRest_bound)
    (_hI16 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLink_tail)
    (_hI17 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLower_bound)
    (_hI18 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.failedTest_le)
    (_hAddedO068 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_tail_uniform)
    (_hAddedO070 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.extraction_uniform)
    (_hAddedO071 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.link_moments_uniform)
    (_hAddedI24 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq)
    (_hAddedI25 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields)
    (hAddedP018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX)
    (hAddedP024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le)
    (_hAddedO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hAddedP027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison)
    (_hAddedC001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling)
    (_hAddedP028 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_world_link_law)
    (_hAddedP029 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_column_link_law)
    (_hAddedP030 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.transition_row_mesh)
    (_hAddedP031 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.transitionLink_transport)
    (_hAddedI1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison)
    (_hAddedI2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound)
    (_hAddedI3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse)
    (_hAddedI4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound)
    (_hAddedI5 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.crossing_lower)
    (_hAddedI6 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (_hAddedI7 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields)
    (_hAddedI9 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound)
    (_hAddedI11 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.commonGauge_bound)
    (_hAddedI12 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit)
    (_hAddedI13 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionSwitch_bound)
    (_hAddedI15 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLink_law)
    (_hAddedI23 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_nonempty_crossings) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ))
  (t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
  (_hinit :
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t)),
      AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I)
  (_h1 : AhlbergHoffman.Strict.R415.Integrator.H1 (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h2 : AhlbergHoffman.Strict.R415.Integrator.H2 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h3 : AhlbergHoffman.Strict.R415.Integrator.H3 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h4 : AhlbergHoffman.Strict.R415.Integrator.H4 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t)),
  AhlbergHoffman.Strict.R415.Integrator.H5 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric t hinit h1 h2 h3 h4 I _
  have hI := hinit I
  have hside : Improvement.Side I :=
    Proofs.PilotAssembly.side_of_ordered hPF hp hMoment hμ hnumeric.2.2.2.1 I hI.1 hI.2
  have hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ) :=
    hnumeric.2.2.2.2.1 (Proofs.PilotAssembly.orderedRun hPF hp hMoment hμ I hI.1 hI.2)
  obtain ⟨hH66', -, -⟩ := hnumeric.2.2.1 I.f I.request
  have hH66 : I.plan.H = 66 := hH66'
  exact Proofs.PilotAssembly.primaryEstimates_fieldsAt hPF hp hMoment hμ hnumeric I hside
    (fun a => hAddedP018 hPF hp hMoment hμ I a 0)
    (fun a => by
      have h := hAddedP024 hPF hp hMoment hμ I hside.local_side.divisible hfine hH66.ge a
      rwa [hH66] at h)
    (Integrator.matchedCap_of_parts (construction hPF hp hMoment hμ t) h1 h2 h3 h4 I)

/-- Discharge the previously listed source lemmas. -/
theorem primary_estimates_assembly :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ))
  (t :
    AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
  (_hinit :
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceSchedule hPF hp hMoment hμ t)),
      AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I)
  (_h1 : AhlbergHoffman.Strict.R415.Integrator.H1 (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h2 : AhlbergHoffman.Strict.R415.Integrator.H2 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h3 : AhlbergHoffman.Strict.R415.Integrator.H3 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t))
  (_h4 : AhlbergHoffman.Strict.R415.Integrator.H4 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t)),
  AhlbergHoffman.Strict.R415.Integrator.H5 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) :=
  primary_estimates_assembly_obligation @AhlbergHoffman.Strict.R415.Closure.Improvement.error_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionRest_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLink_tail @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLower_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.failedTest_le @AhlbergHoffman.Strict.R415.Closure.access_tail_uniform @AhlbergHoffman.Strict.R415.Closure.extraction_uniform @AhlbergHoffman.Strict.R415.Closure.link_moments_uniform @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling @AhlbergHoffman.Strict.R415.Closure.phased_world_link_law @AhlbergHoffman.Strict.R415.Closure.phased_column_link_law @AhlbergHoffman.Strict.R415.Closure.transition_row_mesh @AhlbergHoffman.Strict.R415.Closure.transitionLink_transport @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.crossing_lower @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.commonGauge_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionSwitch_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.transitionLink_law @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_nonempty_crossings

end AhlbergHoffman.Strict.R415.Closure
