/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.C001
public import AhlbergHoffman.Strict.R415.Closure.Ports.P029

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RowLaw

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `recipe_row_law`: every phased row has the law of the phased slot-0 link,
from the shared row coupling and the law of a phased column. -/
theorem recipe_row_law_obligation
    (hC001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling)
    (hP029 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_column_link_law)

    {P : Measure AhlbergHoffman.Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm}
    {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
    (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : AhlbergHoffman.IsShapeNorm P μ)
    (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
    (hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (hmesh : AhlbergHoffman.Strict.R415.Integrator.PhaseMeshCompatible I.plan.g.s ∅ I.plan.phaseSize)
    (a : Fin (I.plan.links : ℕ)) (i : ℕ) (k : ℤ) :
    Improvement.PhasedRowLaw hPF hp hMoment hμ I a i k := by
  exact Proofs.PilotAccess.phasedRowLaw_of hPF hp hMoment hμ I hmesh a i k
    (fun jj row => hP029 hPF hp hMoment hμ I hdiv (Recipes.Links.templateOrientation I a) jj row)
    (fun q => ⟨_, (hC001 hPF hp hMoment hμ I hdiv _ (Recipes.Links.templateOrientation I a)
        (Recipes.Gauges.orientation_worldKey _ _ _) q).1,
      (hC001 hPF hp hMoment hμ I hdiv _ (Recipes.Links.templateOrientation I a)
        (Recipes.Gauges.orientation_worldKey _ _ _) q).2.2.2.2⟩)

/-- Discharge the listed closed source lemmas. -/
theorem recipe_row_law
    {P : Measure AhlbergHoffman.Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm}
    {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
    (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : AhlbergHoffman.IsShapeNorm P μ)
    (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
    (hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (hmesh : AhlbergHoffman.Strict.R415.Integrator.PhaseMeshCompatible I.plan.g.s ∅ I.plan.phaseSize)
    (a : Fin (I.plan.links : ℕ)) (i : ℕ) (k : ℤ) :
    Improvement.PhasedRowLaw hPF hp hMoment hμ I a i k := by
  exact recipe_row_law_obligation @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling
    @AhlbergHoffman.Strict.R415.Closure.phased_column_link_law hPF hp hMoment hμ I hdiv hfine hmesh a i k

end AhlbergHoffman.Strict.R415.Closure
