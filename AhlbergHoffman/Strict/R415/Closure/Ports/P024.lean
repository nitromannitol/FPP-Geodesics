/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P018
public import AhlbergHoffman.Strict.R415.Closure.Ports.P022
public import AhlbergHoffman.Strict.R415.Closure.Ports.P023
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.NegativeLinkMean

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

/-- The normalized negative part of the phased slot link has mean at most `phasedNegativeConstant H`, stated for the actual phased objects, with no input record assumed. -/
theorem negative_phasedX_mean_le_obligation
    (hP018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX)
    (hP022 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.ae_negative_phasedValue_le)
    (hP023 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integral_phasedNegativeEnvelope_le)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (a : Fin (I.plan.links : ℕ)) :
    (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω/I.β)) 0 ∂I.Q F) ≤
      phasedNegativeConstant I.plan.H := by
  exact Proofs.PilotPorts.negative_phasedX_mean_le_of_envelope hPF hp hMoment hμ I a
    (hP018 hPF hp hMoment hμ I a 0)
    (hP022 hPF hp hMoment hμ I hdiv hfine hH WorldKind.primary (Links.templateOrientation I a))
    (hP023 hPF hp hMoment hμ I hdiv hfine hH WorldKind.primary (Links.templateOrientation I a))

/-- Discharge the listed closed source lemmas. -/
theorem negative_phasedX_mean_le (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (a : Fin (I.plan.links : ℕ)) :
    (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω/I.β)) 0 ∂I.Q F) ≤
      phasedNegativeConstant I.plan.H := by
  apply negative_phasedX_mean_le_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP018 := @AhlbergHoffman.Strict.R415.Closure.integrable_negative_phasedX) (hP022 := @AhlbergHoffman.Strict.R415.Closure.ae_negative_phasedValue_le) (hP023 := @AhlbergHoffman.Strict.R415.Closure.integral_phasedNegativeEnvelope_le)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
