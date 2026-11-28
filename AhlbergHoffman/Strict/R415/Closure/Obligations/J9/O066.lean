/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O020
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O021
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O040
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O065
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.CutUniform
public import AhlbergHoffman.Strict.R415.Closure.Proofs.Design2.ExteriorFactor
public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `cut_uniform`. -/
theorem cut_uniform_obligation
    (_hO020 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event)
    (hO021 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.uniform_cut_event_probability)
    (hO040 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.regular_event_probability)
    (hO065 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.metric_uniform) :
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
    (I.Q F : (a : Set I.Ω) → ENNReal) (AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I)ᶜ ≤
      ENNReal.ofReal (1 / 8 : ℝ) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric
  have h021 := fun (f : FlatFace μ)
      (r : Integrator.Request ((orderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) =>
    hO021 hPF hp hMoment hAtom hμ
      (sourceDesign p ((orderedData hPF hp hMoment hμ).schedule.plan f r).g o
        ((orderedData hPF hp hMoment hμ).schedule.plan f r).H
        ((orderedData hPF hp hMoment hμ).candidates f r))
      _ _ (hnumeric.2.2.1 f r).1.ge (hnumeric.2.2.1 f r).2.1.ge
      (Proofs.PilotAudited.sourceDesign_sep _ _ _ _
        (Proofs.Design2.exteriorGeometryFactor_source hPF hp hMoment hμ f r
          (source_frame_exists hPF hp hMoment hμ f r) o))
      (Proofs.PilotAudited.sourceDesign_tuples _ _ _ _ (hnumeric.2.2.2.2.2.2.1 f r).1)
      _ _ (hnumeric.2.2.2.2.2.2.2.2.1 f r o).2.2.2.2.2.2.2.2.1
      (Proofs.PilotAudited.max_lt_gaugeExponent hp)
      (Proofs.PilotAudited.sourceDesign_balance _ _ _ _ _ (hnumeric.2.2.2.2.2.2.1 f r).1
        (hnumeric.2.2.2.2.2.2.1 f r).2)
  choose N hN using h021
  exact Proofs.PilotAudited.cut_uniform_of hPF hp hMoment hμ hnumeric N
    (fun t I o hside hfine hNle => hN I.f I.request o _ I rfl rfl
      ⟨hside.two_links, hside.geometry_s, hside.phase_divisor,
        ⟨hside.local_side.plan.radius, hside.local_side.plan.coefficient,
          hside.local_side.divisible, hside.local_side.large⟩, hside.fine, hside.rows⟩
      rfl hside.local_side.divisible hNle hfine o)
    (fun t I hdiv hfine => hO040 hPF hp hMoment hAtom hμ I hdiv hfine)
    (hO065 hPF hp hMoment hAtom hμ hnumeric)

/-- Discharge the previously listed source lemmas. -/
theorem cut_uniform :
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
    (I.Q F : (a : Set I.Ω) → ENNReal) (AhlbergHoffman.Strict.R415.Closure.cutAt hPF hp hMoment hμ I)ᶜ ≤
      ENNReal.ofReal (1 / 8 : ℝ) :=
  cut_uniform_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event @AhlbergHoffman.Strict.R415.Closure.uniform_cut_event_probability @AhlbergHoffman.Strict.R415.Closure.regular_event_probability @AhlbergHoffman.Strict.R415.Closure.metric_uniform

end AhlbergHoffman.Strict.R415.Closure
