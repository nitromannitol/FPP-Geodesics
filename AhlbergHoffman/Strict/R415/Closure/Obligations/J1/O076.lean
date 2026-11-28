/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CompletedShift

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- The completed lattice shift of a world preserves the product law `I.Q F`. -/
theorem measurePreserving_completedLatticeShift :
    ∀ {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}, ∀ (_hPF : AhlbergHoffman.IsIIDWeights P F) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (w : AhlbergHoffman.Strict.R415.WorldKey) (z : ℤ × ℤ), MeasurePreserving (AhlbergHoffman.Strict.R415.Closure.completedLatticeShift I w z) (I.Q F) (I.Q F) := by
  intro P _ F _ p μ S _ I w z
  exact Proofs.PilotAccess.measurePreserving_completedLatticeShift' I w z

/-- Conditional statement: the measure-preserving lattice shift and the proved phase-key
permutation show that the actual `H4` world's completed coarse translation preserves its product
law. -/
theorem measurePreserving_completedCoarseShift
    {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm}
    {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
    (hPF : AhlbergHoffman.IsIIDWeights P F)
    (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
    (w : AhlbergHoffman.Strict.R415.WorldKey)
    (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site) :
    MeasurePreserving (completedCoarseShift I w d) (I.Q F) (I.Q F) :=
  (AhlbergHoffman.Strict.R415.Integrator.measurePreserving_phaseSiteShift I
    (fun v => -AhlbergHoffman.Strict.R415.Integrator.wallLongitudinalDisplacement I d v)).comp
      (measurePreserving_completedLatticeShift hPF I w
        (AhlbergHoffman.Strict.R415.Integrator.siteDisplacement I d))

end AhlbergHoffman.Strict.R415.Closure
