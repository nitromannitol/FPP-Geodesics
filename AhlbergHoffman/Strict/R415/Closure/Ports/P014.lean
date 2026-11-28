/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P013
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.References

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

omit hPF hp hMoment hμ in
/-- The phased reference is at the nearest marked height: the mesh row of its nominal point is within `1/2` of `z₂ + a/m`, stated for the actual phased objects, with no input record assumed. -/
theorem phasedReference_nearest_obligation
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (_hP013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart)
    (I : Run P p S) (_hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) :
    |(Gauges.meshPoint I w (phasedNominalPoint I (phasedReference I w a z ω) ω)).2-
      ((z.2 : ℝ)+Gauges.phaseFraction I a)| ≤ 1/2 := by
  exact Proofs.PilotPorts.phasedReference_nearest I w a z ω

/-- Discharge the listed closed source lemmas. -/
theorem phasedReference_nearest (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) :
    |(Gauges.meshPoint I w (phasedNominalPoint I (phasedReference I w a z ω) ω)).2-
      ((z.2 : ℝ)+Gauges.phaseFraction I a)| ≤ 1/2 := by
  exact phasedReference_nearest_obligation hPF hp hMoment hμ
    (@AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart) I hdiv hfine w a z ω

end AhlbergHoffman.Strict.R415.Closure
