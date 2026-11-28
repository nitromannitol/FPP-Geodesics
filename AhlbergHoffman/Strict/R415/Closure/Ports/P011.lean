/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P009
public import AhlbergHoffman.Strict.R415.Closure.Ports.P010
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

/-- The column of phased gauges of the marked labels is measurable for the observation σ-algebra of its column support, stated for the actual phased objects, with no input record assumed. -/
theorem measurable_phasedGaugeColumn_obligation
    (hP009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge_observation)
    (hP010 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedSupport_subset_column)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Measurable[World.observation (Gauges.columnSupport I (Gauges.worldKey kind o 0) j (phasedColumnRadius I))] (fun ω k => phasedGauge hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (j,k)) ω) := by
  let _ : MeasurableSpace I.Ω :=
    World.observation (Gauges.columnSupport I (Gauges.worldKey kind o 0) j (phasedColumnRadius I))
  apply measurable_pi_iff.mpr
  intro k
  exact (hP009 hPF hp hMoment hμ I hdiv hfine _).mono
    (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I
      (hP010 hPF hp hMoment hμ I hdiv hfine kind o j k)) le_rfl

/-- Discharge the listed closed source lemmas. -/
theorem measurable_phasedGaugeColumn (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Measurable[World.observation (Gauges.columnSupport I (Gauges.worldKey kind o 0) j (phasedColumnRadius I))] (fun ω k => phasedGauge hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (j,k)) ω) := by
  apply measurable_phasedGaugeColumn_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP009 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGauge_observation) (hP010 := @AhlbergHoffman.Strict.R415.Closure.phasedSupport_subset_column)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
