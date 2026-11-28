/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O076
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O077
public import AhlbergHoffman.Strict.R415.Closure.Ports.P013
public import AhlbergHoffman.Strict.R415.Closure.Ports.P014
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Defs.RowCoupling
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowCrossing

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

/-- The ONE shared row coupling for `recipe_row_law` and the transition link law
(`completed_row_coupling`): environment re-pairing, seed transport, fixed phase keys, mesh
permutation and physical infimum transport must refer to this SAME map.
`measurePreserving_completedLatticeShift` and `environment_completedLatticeShift` provide its
weight part. -/
theorem completed_row_coupling_obligation
    (hO076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift)
    (hO077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift)
    (_hP013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart)
    (_hP014 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedReference_nearest)
    (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (w : WorldKey) (o : Fin 2) (hwo : Gauges.orientation w=o) (q : ℤ) :
    MeasurePreserving (completedRowShift I w o q) (I.Q F) (I.Q F) ∧
    (∀ ω, Gauges.environment I w (completedRowShift I w o q ω) =
      Gauges.environment I w ω ∘ Bridge.edgeShift (rowVector I o q)) ∧
    (∀ ω r i, World.seeds r (completedRowShift I w o q ω) i =
      World.seeds (Recipes.Output.copyShift Recipes.Output.KeyShift.fixed (rowVector I o q) r) ω
        (I.U.shift (rowVector I o q) i)) ∧
    (∀ ω v x, World.phases v (completedRowShift I w o q ω) x =
      (finCycle (rowResidue I q)).symm (World.phases v ω x)) ∧
    ∀ (j : ℤ) (row : ℝ),
      (fun ω => phasedInfimum hPF hp hMoment hμ I w j
        (row+(q : ℝ)/(I.plan.phaseSize : ℝ)) ω) =ᵐ[I.Q F]
      (fun ω => phasedInfimum hPF hp hMoment hμ I w j row (completedRowShift I w o q ω)) := by
  have hmp : MeasurePreserving (completedRowShift I w o q) (I.Q F) (I.Q F) :=
    (Integrator.measurePreserving_phaseMap I _).comp
      ((Integrator.measurePreserving_phaseSiteShift I _).comp (hO076 hPF I w (rowVector I o q)))
  have henv : ∀ ω, Gauges.environment I w (completedRowShift I w o q ω) =
      Gauges.environment I w ω ∘ Bridge.edgeShift (rowVector I o q) := fun ω =>
    (Proofs.PilotCoupling.environment_rowShift I w o q _ w ω).trans
      (hO077 hPF I w (rowVector I o q) ω)
  refine ⟨hmp, henv, fun ω r i => Proofs.PilotCoupling.seeds_rowShift I w o q ω r i,
    fun ω v x => Proofs.PilotCoupling.phases_rowShift I w o q ω v x, fun j row => ?_⟩
  obtain ⟨kind, x, hw⟩ : ∃ kind x, w = Gauges.worldKey kind o x :=
    ⟨_, _, Proofs.PilotReplacement.worldKey_of_orientation w hwo⟩
  subst hw
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have henv' : ∀ ω, Gauges.environment I (Gauges.worldKey kind o x)
      (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      Shape.shift (rowVector I o q) (Gauges.environment I (Gauges.worldKey kind o x) ω) :=
    fun ω => (henv ω).trans (Shape.shift_apply _ _).symm
  filter_upwards [Proofs.PilotCoupling.ae_wall_rowShift hPF I kind o x q h henv',
    Proofs.PilotCoupling.ae_markedGauge_rowShift hPF hp hMoment hμ I kind o x q h hmp henv']
    with ω hw hg
  exact Proofs.PilotCoupling.phasedInfimum_rowShift hPF hp hMoment hμ I kind o x h q j row ω
    (henv' ω) (hw j) (hw (j + 1)) (hg j) (hg (j + 1))

/-- Discharge the listed closed source lemmas. -/
theorem completed_row_coupling (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (w : WorldKey) (o : Fin 2) (hwo : Gauges.orientation w=o) (q : ℤ) :
    MeasurePreserving (completedRowShift I w o q) (I.Q F) (I.Q F) ∧
    (∀ ω, Gauges.environment I w (completedRowShift I w o q ω) =
      Gauges.environment I w ω ∘ Bridge.edgeShift (rowVector I o q)) ∧
    (∀ ω r i, World.seeds r (completedRowShift I w o q ω) i =
      World.seeds (Recipes.Output.copyShift Recipes.Output.KeyShift.fixed (rowVector I o q) r) ω
        (I.U.shift (rowVector I o q) i)) ∧
    (∀ ω v x, World.phases v (completedRowShift I w o q ω) x =
      (finCycle (rowResidue I q)).symm (World.phases v ω x)) ∧
    ∀ (j : ℤ) (row : ℝ),
      (fun ω => phasedInfimum hPF hp hMoment hμ I w j
        (row+(q : ℝ)/(I.plan.phaseSize : ℝ)) ω) =ᵐ[I.Q F]
      (fun ω => phasedInfimum hPF hp hMoment hμ I w j row (completedRowShift I w o q ω)) := by
  apply completed_row_coupling_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hO076 := @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift) (hO077 := @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift) (_hP013 := @AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart) (_hP014 := @AhlbergHoffman.Strict.R415.Closure.phasedReference_nearest)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
