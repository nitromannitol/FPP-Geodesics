/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O001
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O076
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O077
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.ColumnLink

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

/-- Internal claim (`phased_column_link_law`) in the transport proof that transition links have the slot-link law. -/
theorem phased_column_link_law_obligation
    (_hO001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_road_covariance)
    (_hO002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance)
    (_hO076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift)
    (_hO077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift)
    (I : Run P p S) (_hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) j row ω).toReal/I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) 0 (row-(j : ℝ)*(I.plan.g.s : ℝ)) ω).toReal/I.β) := by
  exact Proofs.PilotCoupling.column_link_law hPF hp hMoment hμ I o j row

/-- Discharge the listed closed source lemmas. -/
theorem phased_column_link_law (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) j row ω).toReal/I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) 0 (row-(j : ℝ)*(I.plan.g.s : ℝ)) ω).toReal/I.β) := by
  apply phased_column_link_law_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hO001 := @AhlbergHoffman.Strict.R415.Closure.access_road_covariance) (_hO002 := @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance) (_hO076 := @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift) (_hO077 := @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
