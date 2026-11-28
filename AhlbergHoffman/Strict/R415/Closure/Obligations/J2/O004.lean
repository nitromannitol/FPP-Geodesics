/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P011
public import AhlbergHoffman.Strict.R415.Closure.Ports.P017
public import AhlbergHoffman.Strict.R415.Closure.Ports.P019
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LinkColumn

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `measurable_link_column`. A local representative of the whole column is
given on the common tracking event; no pointwise local version of the raw infimum is assumed. -/
theorem measurable_link_column_obligation
    (_hP011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGaugeColumn)
    (_hP017 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedRecipeRows)
    (_hP019 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_exists_minimum)
    :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (j : ℤ),
  ∃ Y : I.Ω → ℤ → ℝ,
  Measurable[AhlbergHoffman.Strict.R415.World.observation (AhlbergHoffman.Strict.R415.Recipes.Gauges.columnSupport I (AhlbergHoffman.Strict.R415.Recipes.Gauges.worldKey AhlbergHoffman.Strict.R415.WorldKind.primary o 0) j (AhlbergHoffman.Strict.R415.Closure.linkColumnRadius I))] Y ∧
    Y =ᵐ[I.Q F] (fun (ω : AhlbergHoffman.Strict.R415.World I.U I.periods I.plan.phaseSize) (k : ℤ) =>
    AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
      (AhlbergHoffman.Strict.R415.Recipes.Gauges.worldKey AhlbergHoffman.Strict.R415.WorldKind.primary o (0 : ℤ × ℤ)) j
      k ω) := by
  intro P _ F _ p μ S hPF hp hMoment _ hμ I hdiv hfine o j
  exact Proofs.PilotGeometry.measurable_link_column hPF hp hMoment hμ I hdiv hfine o j

/-- Discharge the listed closed source lemmas. -/
theorem measurable_link_column :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (j : ℤ),
  ∃ Y : I.Ω → ℤ → ℝ,
  Measurable[AhlbergHoffman.Strict.R415.World.observation (AhlbergHoffman.Strict.R415.Recipes.Gauges.columnSupport I (AhlbergHoffman.Strict.R415.Recipes.Gauges.worldKey AhlbergHoffman.Strict.R415.WorldKind.primary o 0) j (AhlbergHoffman.Strict.R415.Closure.linkColumnRadius I))] Y ∧
    Y =ᵐ[I.Q F] (fun (ω : AhlbergHoffman.Strict.R415.World I.U I.periods I.plan.phaseSize) (k : ℤ) =>
    AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRowValue hPF hp hMoment hμ I
      (AhlbergHoffman.Strict.R415.Recipes.Gauges.worldKey AhlbergHoffman.Strict.R415.WorldKind.primary o (0 : ℤ × ℤ)) j
      k ω) := by
  exact @measurable_link_column_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGaugeColumn @AhlbergHoffman.Strict.R415.Closure.measurable_phasedRecipeRows @AhlbergHoffman.Strict.R415.Closure.phased_exists_minimum

end AhlbergHoffman.Strict.R415.Closure
