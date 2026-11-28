/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J2.O005
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O020
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O066
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O067
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O069
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `extraction_uniform`. -/
theorem extraction_uniform_obligation
    (hO005 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.recipe_row_law)
    (hO020 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event)
    (hO066 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.cut_uniform)
    (hO067 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.rows_uniform)
    (hO069 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.source_record_assembly) :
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
    AhlbergHoffman.Strict.R415.Recipes.Extraction.H4Clause (F := F) I
      (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric
  have hinitU : Integrator.UniformBounds
      (fun (x : Integrator.ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
        (I : Integrator.Run P p (Integrator.withThreshold
          (orderedData hPF hp hMoment hμ).schedule.constants
          (orderedData hPF hp hMoment hμ).schedule.plan x)) =>
        initialBounds hPF hp hMoment hμ (t := x) I) :=
    ⟨(orderedData hPF hp hMoment hμ).schedule.threshold, fun x I hD hN => ⟨hD, hN⟩⟩
  obtain ⟨b, hb⟩ := ((hO066 hPF hp hMoment hAtom hμ hnumeric).and
    (hO067 hPF hp hMoment hAtom hμ hnumeric)).and hinitU
  refine ⟨b, fun x I hD hN => ?_⟩
  obtain ⟨⟨hcutp, hrow⟩, hinit⟩ := hb x I hD hN
  have hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ) :=
    hnumeric.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)
  have hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := by
    have h : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣
        Recipes.Primary.phaseDivisor I.plan * Integrator.PhaseArithmetic.phaseDivisor I.plan :=
      dvd_mul_left _ _
    exact h.trans hinit.1
  exact Proofs.PilotRecords.h4Clause_source hPF hp hMoment hμ hnumeric I hinit
    (fun a i k => hO005 hPF hp hMoment hμ I hdiv hfine
      (Proofs.PilotRecords.phaseMesh_source hPF hp hMoment hμ hnumeric I hinit) a i k)
    (Proofs.PilotRecords.measurableSet_cutAt hPF hp hMoment hμ I
      (fun o => hO020 hPF hp hMoment hAtom hμ _ I o _ _))
    hcutp hrow (fun ω hω a => hO069 hPF hp hMoment hAtom hμ hnumeric I hinit ω hω a)

/-- Discharge the previously listed source lemmas. -/
theorem extraction_uniform :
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
    AhlbergHoffman.Strict.R415.Recipes.Extraction.H4Clause (F := F) I
      (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I) :=
  extraction_uniform_obligation @AhlbergHoffman.Strict.R415.Closure.recipe_row_law @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event @AhlbergHoffman.Strict.R415.Closure.cut_uniform @AhlbergHoffman.Strict.R415.Closure.rows_uniform @AhlbergHoffman.Strict.R415.Closure.source_record_assembly

end AhlbergHoffman.Strict.R415.Closure
