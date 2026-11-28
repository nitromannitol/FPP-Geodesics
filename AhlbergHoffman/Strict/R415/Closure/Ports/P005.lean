/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P006
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality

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

/-- The phased gauge depends only on the coordinates in `phasedSupport`, stated for the actual phased objects, with no input record assumed. -/
theorem phasedGauge_dependsOn_obligation
    (_hP006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.card_phasedPhaseKeys)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) :
    DependsOn I (phasedGauge hPF hp hMoment hμ I l) (phasedSupport I l) := by
  exact Proofs.PilotPorts.phasedGauge_dependsOn hPF hp hMoment hμ I hdiv l

/-- Discharge the listed closed source lemmas. -/
theorem phasedGauge_dependsOn (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) :
    DependsOn I (phasedGauge hPF hp hMoment hμ I l) (phasedSupport I l) := by
  apply phasedGauge_dependsOn_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hP006 := @AhlbergHoffman.Strict.R415.Closure.card_phasedPhaseKeys)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
