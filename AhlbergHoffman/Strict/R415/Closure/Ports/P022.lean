/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P019
public import AhlbergHoffman.Strict.R415.Closure.Ports.P021
public import AhlbergHoffman.Strict.R415.Closure.Ports.P014
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.PhasedEnvelope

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

/-- Almost surely the negative part of the phased link infimum at row `s/2` is at most the phased negative envelope, stated for the actual phased objects, with no input record assumed. -/
theorem ae_negative_phasedValue_le_obligation
    (_hP019 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_exists_minimum)
    (_hP021 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_phasedNegativeEnvelope)
    (_hP014 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedReference_nearest)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (kind : WorldKind) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, max (-(phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o 0) 0 ((I.plan.g.s : ℝ)/2) ω).toReal) 0 ≤
      phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω := by
  exact Proofs.PilotPorts.ae_negative_phasedValue_le hPF hp hMoment hμ I I.plan.H
    ⟨hH, rfl, hdiv, hfine⟩ kind o

/-- Discharge the listed closed source lemmas. -/
theorem ae_negative_phasedValue_le (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (kind : WorldKind) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, max (-(phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o 0) 0 ((I.plan.g.s : ℝ)/2) ω).toReal) 0 ≤
      phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω := by
  apply ae_negative_phasedValue_le_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hP019 := @AhlbergHoffman.Strict.R415.Closure.phased_exists_minimum) (_hP021 := @AhlbergHoffman.Strict.R415.Closure.integrable_phasedNegativeEnvelope) (_hP014 := @AhlbergHoffman.Strict.R415.Closure.phasedReference_nearest)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
