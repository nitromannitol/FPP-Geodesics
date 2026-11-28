/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P012

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J2.O004
public import AhlbergHoffman.Strict.R415.Closure.Ports.P017
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.RowsUniform
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `rows_uniform`. -/
theorem rows_uniform_obligation
    (hO004 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_link_column)
    (_hAddedP012 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.iIndep_phasedGaugeColumns) :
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
    (I.Q F : (a : Set I.Ω) → ENNReal) (AhlbergHoffman.Strict.R415.Closure.rowBadAt hPF hp hMoment hμ I) ≤
      ENNReal.ofReal (1 / 4 : ℝ) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric
  refine ⟨(orderedData hPF hp hMoment hμ).schedule.threshold, fun x I hD hN => ?_⟩
  have hinit : initialBounds hPF hp hMoment hμ (t := x) I := ⟨hD, hN⟩
  have hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) :=
    hnumeric.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)
  have hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := by
    have h : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣
        Recipes.Primary.phaseDivisor I.plan * Integrator.PhaseArithmetic.phaseDivisor I.plan :=
      dvd_mul_left _ _
    exact h.trans hD
  exact Proofs.PilotRecords.phasedRowBad_le hPF hp hMoment hμ hnumeric I hinit
    (fun a i k => measurable_phasedRecipeRows hPF hp hMoment hμ I a i k)
    (fun o c => hO004 hPF hp hMoment hAtom hμ I hdiv hfine o c)

/-- Discharge the previously listed source lemmas. -/
theorem rows_uniform :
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
    (I.Q F : (a : Set I.Ω) → ENNReal) (AhlbergHoffman.Strict.R415.Closure.rowBadAt hPF hp hMoment hμ I) ≤
      ENNReal.ofReal (1 / 4 : ℝ) :=
  rows_uniform_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_link_column @AhlbergHoffman.Strict.R415.Closure.iIndep_phasedGaugeColumns

end AhlbergHoffman.Strict.R415.Closure
