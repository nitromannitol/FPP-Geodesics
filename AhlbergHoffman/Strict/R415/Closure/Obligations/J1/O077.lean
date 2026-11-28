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

/-- The environment of a world after the completed lattice shift is the shifted environment:
`environment (shift ω) = environment ω ∘ edgeShift z`. -/
theorem environment_completedLatticeShift :
    ∀ {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}, ∀ (_hPF : AhlbergHoffman.IsIIDWeights P F) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (w : AhlbergHoffman.Strict.R415.WorldKey) (z : ℤ × ℤ) (ω : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.environment I w (AhlbergHoffman.Strict.R415.Closure.completedLatticeShift I w z ω) = AhlbergHoffman.Strict.R415.Recipes.Gauges.environment I w ω ∘ AhlbergHoffman.Bridge.edgeShift z := by
  intro P _ F _ p μ S _ I w z ω
  exact Proofs.PilotAccess.environment_completedLatticeShift' I w z ω

end AhlbergHoffman.Strict.R415.Closure
