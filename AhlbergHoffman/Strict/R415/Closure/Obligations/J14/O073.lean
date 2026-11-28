/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P027
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Covariance

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Obligations.Shared.O079
public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseImprovement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `replacement_assembly`: assemble `H6` on `localizedConstruction` from the
replacement inputs, then use the almost sure transfer `h6_transfer_localized`. `fieldsAt`
does not satisfy the exact charge premise before that transfer. -/
theorem replacement_assembly_obligation
    (hO079 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.h6_transfer_localized)
    (_hI2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound)
    (_hI19 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.Z_localized)
    (_hI20 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_localized)
    (_hI21 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_localized)
    (_hI22 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.slot_covariant)
    (_hAddedI24 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq)
    (_hAddedI25 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields)
    (_hAddedO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hAddedP027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison)
    (_hAddedI1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison)
    (_hAddedI3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse)
    (_hAddedI6 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (_hAddedI12 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit)
    (_hAddedI22a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.wall_slotShift)
    (_hAddedI22b : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_road_slotShift)
    (_hAddedI22c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_phasedGauge_slotShift)
    (_hAddedI22d : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.phasedInfimum_slotShift)
    (_hAddedI22e : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_slotShift)
    (_hAddedI22f : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_slotShift)
    (_hAddedI22g : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_slotShift) :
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
  AhlbergHoffman.Strict.R415.Integrator.H6 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric t hinit
  have hside : ∀ I : Integrator.Run P p (sourceSchedule hPF hp hMoment hμ t), Improvement.Side I :=
    fun I => Proofs.PilotAssembly.side_of_ordered hPF hp hMoment hμ hnumeric.2.2.2.1 I
      (hinit I).1 (hinit I).2
  exact hO079 hPF hp hMoment hμ t hside
    (Proofs.PilotAssembly.h6_localized hPF hp hMoment hμ hnumeric t hside)

/-- Discharge the previously listed source lemmas. -/
theorem replacement_assembly :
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
  AhlbergHoffman.Strict.R415.Integrator.H6 (F := F) (AhlbergHoffman.Strict.R415.Closure.construction hPF hp hMoment hμ t) :=
  replacement_assembly_obligation @AhlbergHoffman.Strict.R415.Closure.h6_transfer_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.labelPeriod_bound @AhlbergHoffman.Strict.R415.Closure.Improvement.Z_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_localized @AhlbergHoffman.Strict.R415.Closure.Improvement.slot_covariant @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_local_eq @AhlbergHoffman.Strict.R415.Closure.Improvement.measurable_localFields @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.phase_average_gauge_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.gauge_label_comparison @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit @AhlbergHoffman.Strict.R415.Closure.Improvement.wall_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_road_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_phasedGauge_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.phasedInfimum_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.primaryMinimum_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.transition_slotShift @AhlbergHoffman.Strict.R415.Closure.Improvement.spare_slotShift

end AhlbergHoffman.Strict.R415.Closure
