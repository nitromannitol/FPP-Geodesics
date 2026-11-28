/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P011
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

/-- Columns of phased gauges more than `2 · phasedColumnRadius` apart are independent, stated for the actual phased objects, with no input record assumed. -/
theorem iIndep_phasedGaugeColumns_obligation
    (hP011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGaugeColumn)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) {α : Type} (J : α → ℤ)
    (hJ : Pairwise fun a b => 2*(phasedColumnRadius I : ℤ) < |J a-J b|) :
    iIndepFun (fun a ω k => phasedGauge hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (J a,k)) ω) (I.Q F) := by
  let sigma : I.Coord → MeasurableSpace I.Ω :=
    fun i => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance
  have hσ : ∀ i, sigma i ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
    fun i => (measurable_pi_apply i).comap_le
  have hi := (iIndepFun_iff_iIndep _ _ _).mp
    (Recipes.Integrator.LinkCoding.MomentEstimates.independent_coordinates (F := F) I)
  exact P4.iIndepFun_of_disjoint_supports sigma hσ hi
    (fun a => Gauges.columnSupport I (Gauges.worldKey kind o 0) (J a) (phasedColumnRadius I))
    (fun a b hab => Gauges.columnSupport_disjoint I _ _ _ _ (hJ hab)) _
    (fun a => hP011 hPF hp hMoment hμ I hdiv hfine kind o (J a))

/-- Discharge the listed closed source lemmas. -/
theorem iIndep_phasedGaugeColumns (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (kind : WorldKind) (o : Fin 2) {α : Type} (J : α → ℤ)
    (hJ : Pairwise fun a b => 2*(phasedColumnRadius I : ℤ) < |J a-J b|) :
    iIndepFun (fun a ω k => phasedGauge hPF hp hMoment hμ I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) (J a,k)) ω) (I.Q F) := by
  apply iIndep_phasedGaugeColumns_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP011 := @AhlbergHoffman.Strict.R415.Closure.measurable_phasedGaugeColumn)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
