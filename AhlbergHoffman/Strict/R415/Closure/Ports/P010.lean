/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P005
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

omit hPF hp hMoment hμ in
/-- The phased support of a marked label lies in the column support of its column, stated for the actual phased objects, with no input record assumed. -/
theorem phasedSupport_subset_column_obligation
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (_hP005 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn)
    (I : Run P p S) (_hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) (j k : ℤ) :
    phasedSupport I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (j,k)) ⊆ Gauges.columnSupport I (Gauges.worldKey kind o 0) j (phasedColumnRadius I) := by
  exact Proofs.PilotPorts.phasedSupport_subset_column I kind o j k

/-- Discharge the listed closed source lemmas. -/
theorem phasedSupport_subset_column (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) (j k : ℤ) :
    phasedSupport I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (j,k)) ⊆ Gauges.columnSupport I (Gauges.worldKey kind o 0) j (phasedColumnRadius I) := by
  exact phasedSupport_subset_column_obligation hPF hp hMoment hμ
    (@AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn) I hdiv hfine kind o j k

end AhlbergHoffman.Strict.R415.Closure
