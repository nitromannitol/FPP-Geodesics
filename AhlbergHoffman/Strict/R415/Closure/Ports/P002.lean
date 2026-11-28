/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeBasics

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

/-- Phased version of `AhlbergHoffman.Strict.R415.Recipes.Integrator.gauge_ae_projectedGauge`, stated for the actual phased objects, with no input record assumed. -/
theorem phasedGauge_ae_projectedGauge (I : Run P p S) (l : I.Λ) :
    phasedGauge hPF hp hMoment hμ I l =ᵐ[I.Q F] phasedProjectedGauge hPF hp hMoment hμ I l := by
  exact Proofs.PilotPorts.phasedGauge_ae_projected hPF hp hMoment hμ I l

end AhlbergHoffman.Strict.R415.Closure
