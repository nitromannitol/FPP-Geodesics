/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Roads
public import AhlbergHoffman.Strict.R415.Closure.Output.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P027
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Covariance
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Output.SelectedLinks
public import AhlbergHoffman.Strict.R415.Closure.Output.Accounting

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseImprovement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.WorldRoads

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `world_roads_assembly` (assembly of the world and road statements). -/
theorem world_roads_assembly_obligation
    (_hU8 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localOutput)
    (_hU9 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_tracking)
    (_hU11 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.localOutput_local)
    (_hU13 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_alignedOutput_covariant)
    (_hU14 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.integrable_localPeriodCost)
    (_hAddedU8L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localOutput)
    (_hAddedU24 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_localCarrier_eq)
    (_hAddedO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hAddedP027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison)
    (_hAddedI1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison)
    (_hAddedI2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound)
    (_hAddedI3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse)
    (_hAddedI4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound)
    (_hAddedI5 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.crossing_lower)
    (_hAddedI6 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (_hAddedI7 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields)
    (_hAddedI9 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound)
    (_hAddedI10 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_bound)
    (_hAddedI12 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit)
    (_hAddedI19L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.Z_localized)
    (_hAddedI20L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_localized)
    (_hAddedI21L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_localized)
    (_hAddedI22 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.slot_covariant)
    (_hAddedI22a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.wall_slotShift)
    (_hAddedI22b : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_road_slotShift)
    (_hAddedI22c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_phasedGauge_slotShift)
    (_hAddedI22d : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.phasedInfimum_slotShift)
    (_hAddedI22e : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_slotShift)
    (_hAddedI22f : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_slotShift)
    (_hAddedI22g : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_slotShift)
    (_hAddedI23 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_nonempty_crossings)
    (_hAddedI24 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq)
    (_hAddedI25 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields)
    (_hAddedU1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks)
    (_hAddedU2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurableSet_localSelectedCode)
    (_hAddedU3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_selectedCode_covariant)
    (_hAddedU4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTests)
    (_hAddedU5L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localPrimaryPieces)
    (_hAddedU6 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_spareRoad)
    (_hAddedU7L : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTransitionPieces)
    (_hAddedU10 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.localPiecesAgree)
    (_hAddedU12 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_piecesShift)
    (_hAddedU15 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost)
    (_hAddedU16 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes)
    (_hAddedU17 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_localCharge)
    (_hAddedU19 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.integrable_cutGauge)
    (_hAddedU20 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_displacement)
    (_hAddedU22 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurableSet_localSelectedCode)
    (_hAddedU23 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTests)
    (_hAddedU5 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localPrimaryPieces)
    (_hAddedU7 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTransitionPieces) :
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
      AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I),
  AhlbergHoffman.Strict.R415.Integrator.H7 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric t hinit
  have hside : ∀ I : Integrator.Run P p (sourceSchedule hPF hp hMoment hμ t), Improvement.Side I :=
    fun I => Proofs.PilotAssembly.side_of_ordered hPF hp hMoment hμ hnumeric.2.2.2.1 I
      (hinit I).1 (hinit I).2
  exact Output.h7_of_worldRoadInputs (construction hPF hp hMoment hμ t) hPF fun I =>
    Proofs.PilotAssembly.worldRoadInputs_fieldsAt hPF hp hMoment hμ hnumeric t hside I

/-- Discharge the previously listed source lemmas. -/
theorem world_roads_assembly :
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
      AhlbergHoffman.Strict.R415.Closure.initialBounds hPF hp hMoment hμ I),
  AhlbergHoffman.Strict.R415.Integrator.H7 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) :=
  world_roads_assembly_obligation @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localOutput @AhlbergHoffman.Strict.R415.Closure.Output.ae_tracking @AhlbergHoffman.Strict.R415.Closure.Output.localOutput_local @AhlbergHoffman.Strict.R415.Closure.Output.ae_alignedOutput_covariant @AhlbergHoffman.Strict.R415.Closure.Output.integrable_localPeriodCost @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localOutput @AhlbergHoffman.Strict.R415.Closure.Output.ae_localCarrier_eq @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse @AhlbergHoffman.Strict.R415.Closure.Improvement.switch_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.crossing_lower @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_fields @AhlbergHoffman.Strict.R415.Closure.Improvement.baseline_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit @AhlbergHoffman.Strict.R415.Closure.Improvement.Z_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.slot_covariant @AhlbergHoffman.Strict.R415.Closure.Improvement.wall_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_road_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_phasedGauge_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.phasedInfimum_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_nonempty_crossings @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks @AhlbergHoffman.Strict.R415.Closure.Output.measurableSet_localSelectedCode @AhlbergHoffman.Strict.R415.Closure.Output.ae_selectedCode_covariant @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTests @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localPrimaryPieces @AhlbergHoffman.Strict.R415.Closure.Output.measurable_spareRoad @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTransitionPieces @AhlbergHoffman.Strict.R415.Closure.Output.localPiecesAgree @AhlbergHoffman.Strict.R415.Closure.Output.ae_piecesShift @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes @AhlbergHoffman.Strict.R415.Closure.Output.ae_localCharge @AhlbergHoffman.Strict.R415.Closure.Output.integrable_cutGauge @AhlbergHoffman.Strict.R415.Closure.Output.ae_displacement @AhlbergHoffman.Strict.R415.Closure.Output.measurableSet_localSelectedCode @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTests @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localPrimaryPieces @AhlbergHoffman.Strict.R415.Closure.Output.measurable_localTransitionPieces

end AhlbergHoffman.Strict.R415.Closure
