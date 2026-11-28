/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P001
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- Measurability of the phased recipe rows, stated for the actual phased objects, with no input record assumed. -/
theorem measurable_phasedRecipeRows_obligation
    (_hP001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge)
    (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) :
    Measurable (phasedRecipeRows hPF hp hMoment hμ I a j k) := by
  exact Proofs.PilotPorts.measurable_phasedRecipeRows hPF hp hMoment hμ I a j k

/-- Discharge the listed closed source lemmas. -/
theorem measurable_phasedRecipeRows (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) :
    Measurable (phasedRecipeRows hPF hp hMoment hμ I a j k) := by
  apply measurable_phasedRecipeRows_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hP001 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge)

end AhlbergHoffman.Strict.R415.Closure
