/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P002
public import AhlbergHoffman.Strict.R415.Closure.Ports.P003
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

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

/-- The phased gauge has the mean of the potential `Gauges.potential`, stated for the actual phased objects, with no input record assumed. -/
theorem integral_phasedGauge_obligation
    (hP002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_ae_projectedGauge)
    (_hP003 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge)
    (I : Run P p S) (l : I.Λ) :
    (∫ ω, phasedGauge hPF hp hMoment hμ I l ω ∂I.Q F) = ∫ ω, Gauges.potential hPF hp hMoment hμ I l ω ∂I.Q F := by
  rw [integral_congr_ae (hP002 hPF hp hMoment hμ I l)]
  exact Proofs.PilotPorts.integral_phasedProjectedGauge hPF hp hMoment hμ I l

/-- Discharge the listed closed source lemmas. -/
theorem integral_phasedGauge (I : Run P p S) (l : I.Λ) :
    (∫ ω, phasedGauge hPF hp hMoment hμ I l ω ∂I.Q F) = ∫ ω, Gauges.potential hPF hp hMoment hμ I l ω ∂I.Q F := by
  apply integral_phasedGauge_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP002 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_ae_projectedGauge) (_hP003 := @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge)

end AhlbergHoffman.Strict.R415.Closure
