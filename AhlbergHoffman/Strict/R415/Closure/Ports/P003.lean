/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P002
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

/-- Phased version of `AhlbergHoffman.Strict.R415.Recipes.Integrator.integrable_gauge`, stated for the actual phased objects, with no input record assumed. -/
theorem integrable_phasedGauge_obligation
    (hP002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_ae_projectedGauge)
    (I : Run P p S) (l : I.Λ) :
    Integrable (phasedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  exact (Proofs.PilotPorts.integrable_phasedProjectedGauge hPF hp hMoment hμ I l).congr
    (hP002 hPF hp hMoment hμ I l).symm

/-- Discharge the listed closed source lemmas. -/
theorem integrable_phasedGauge (I : Run P p S) (l : I.Λ) :
    Integrable (phasedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  apply integrable_phasedGauge_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP002 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_ae_projectedGauge)

end AhlbergHoffman.Strict.R415.Closure
