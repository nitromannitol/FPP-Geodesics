/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P003
public import AhlbergHoffman.Strict.R415.Closure.Ports.P016
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.NegativePart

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

/-- Integrability of the normalized negative part of the phased link, stated for the actual phased objects, with no input record assumed. -/
theorem integrable_negative_phasedX_obligation
    (hP003 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge)
    (_hP016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedX)
    (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Integrable (fun ω => max (-(phasedX hPF hp hMoment hμ I a i ω/I.β)) 0) (I.Q F) := by
  exact Proofs.PilotPorts.integrable_negative_phasedX hPF hp hMoment hμ I
    (fun l => hP003 hPF hp hMoment hμ I l) a i

/-- Discharge the listed closed source lemmas. -/
theorem integrable_negative_phasedX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Integrable (fun ω => max (-(phasedX hPF hp hMoment hμ I a i ω/I.β)) 0) (I.Q F) := by
  apply integrable_negative_phasedX_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP003 := @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge) (_hP016 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedX)

end AhlbergHoffman.Strict.R415.Closure
