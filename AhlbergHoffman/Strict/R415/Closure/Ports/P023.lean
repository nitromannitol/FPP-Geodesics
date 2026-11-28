/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P021
public import AhlbergHoffman.Strict.R415.Closure.Ports.P015
public import AhlbergHoffman.Strict.R415.Closure.Ports.P006
public import AhlbergHoffman.Strict.R415.Closure.Ports.P007
public import AhlbergHoffman.Strict.R415.Closure.Ports.P008
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.NegativeMean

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

/-- The mean of the phased negative envelope is at most `phasedNegativeConstant H · β`, stated for the actual phased objects, with no input record assumed. -/
theorem integral_phasedNegativeEnvelope_le_obligation
    (_hO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hP021 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_phasedNegativeEnvelope)
    (_hP015 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedRegistration_nearest)
    (_hP006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.card_phasedPhaseKeys)
    (_hP007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedSpatialSupport_subset_box)
    (_hP008 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_withPhases_dependsOn_box)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (kind : WorldKind) (o : Fin 2) :
    (∫ ω, phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω ∂I.Q F) ≤
      phasedNegativeConstant I.plan.H*I.β := by
  exact Proofs.PilotPorts.integral_phasedNegativeEnvelope_le hPF hp hMoment hμ I hdiv hfine hH kind o

/-- Discharge the listed closed source lemmas. -/
theorem integral_phasedNegativeEnvelope_le (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H) (kind : WorldKind) (o : Fin 2) :
    (∫ ω, phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω ∂I.Q F) ≤
      phasedNegativeConstant I.plan.H*I.β := by
  apply integral_phasedNegativeEnvelope_le_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hO006 := @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean) (_hP021 := @AhlbergHoffman.Strict.R415.Closure.integrable_phasedNegativeEnvelope) (_hP015 := @AhlbergHoffman.Strict.R415.Closure.phasedRegistration_nearest) (_hP006 := @AhlbergHoffman.Strict.R415.Closure.card_phasedPhaseKeys) (_hP007 := @AhlbergHoffman.Strict.R415.Closure.phasedSpatialSupport_subset_box) (_hP008 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_withPhases_dependsOn_box)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
