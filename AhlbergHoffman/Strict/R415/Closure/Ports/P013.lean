/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
/-- The phased reference of the mesh index `z` in the world shifted by `i` periods is the wall `z.1 + i` at the marked cut `⌈z₂ + a/m - y₂ - 1/2⌉`, where `y` is the mesh point of the wall's displacement, stated for the actual phased objects, with no input record assumed. -/
theorem phasedReference_periodStart
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (I : Run P p S) (_hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) (i : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) :
    let w := Gauges.worldKey kind o (i • I.periods o)
    let r := Gauges.wallCopy I w (z.1+i)
    phasedReference I w a z ω = (w,r,
      ⌈(z.2 : ℝ)+Gauges.phaseFraction I a-
        (Gauges.meshPoint I w (toPlane (Gauges.displacement I r ω))).2-1/2⌉,0) := by
  simp only [phasedReference, Gauges.absoluteStartColumn_worldKey_period]

end AhlbergHoffman.Strict.R415.Closure
