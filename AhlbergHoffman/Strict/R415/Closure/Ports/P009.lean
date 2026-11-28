/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P001
public import AhlbergHoffman.Strict.R415.Closure.Ports.P005
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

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

/-- The phased gauge is measurable for the observation σ-algebra of `phasedSupport`, stated for the actual phased objects, with no input record assumed. -/
theorem measurable_phasedGauge_observation_obligation
    (hP001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge)
    (hP005 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) :
    Measurable[World.observation (phasedSupport I l)] (phasedGauge hPF hp hMoment hμ I l) := by
  exact measurable_observation_of_dependsOn I (hP001 hPF hp hMoment hμ I l)
    (hP005 hPF hp hMoment hμ I hdiv hfine l)
    (Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F)))

/-- Discharge the listed closed source lemmas. -/
theorem measurable_phasedGauge_observation (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) :
    Measurable[World.observation (phasedSupport I l)] (phasedGauge hPF hp hMoment hμ I l) := by
  apply measurable_phasedGauge_observation_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP001 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge) (hP005 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
