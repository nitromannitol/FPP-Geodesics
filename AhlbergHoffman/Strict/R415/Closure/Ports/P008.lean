/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P005
public import AhlbergHoffman.Strict.R415.Closure.Ports.P007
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

/-- At fixed phases the phased gauge depends only on the coordinates in `phasedSpatialSupport`, stated for the actual phased objects, with no input record assumed. -/
theorem phasedGauge_withPhases_dependsOn_box_obligation
    (hP005 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn)
    (_hP007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedSpatialSupport_subset_box)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    DependsOn I (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) (phasedSpatialSupport I l) := by
  exact Proofs.PilotPorts.phasedGauge_withPhases_dependsOn hPF hp hMoment hμ I l
    (hP005 hPF hp hMoment hμ I hdiv hfine l) π

/-- Discharge the listed closed source lemmas. -/
theorem phasedGauge_withPhases_dependsOn_box (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    DependsOn I (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) (phasedSpatialSupport I l) := by
  apply phasedGauge_withPhases_dependsOn_box_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP005 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_dependsOn) (_hP007 := @AhlbergHoffman.Strict.R415.Closure.phasedSpatialSupport_subset_box)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
