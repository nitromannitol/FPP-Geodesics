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

/-- Measurability of the phased link `phasedX`, stated for the actual phased objects, with no input record assumed. -/
theorem measurable_phasedX_obligation
    (_hP001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge)
    (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Measurable (phasedX hPF hp hMoment hμ I a i) := by
  exact Proofs.PilotPorts.measurable_phasedX hPF hp hMoment hμ I a i

/-- Discharge the listed closed source lemmas. -/
theorem measurable_phasedX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Measurable (phasedX hPF hp hMoment hμ I a i) := by
  apply measurable_phasedX_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hP001 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge)

end AhlbergHoffman.Strict.R415.Closure
