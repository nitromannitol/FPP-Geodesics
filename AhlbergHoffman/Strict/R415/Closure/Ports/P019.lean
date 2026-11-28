/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability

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

/-- Phased version of `AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.exists_minimum`, stated for the actual phased objects, with no input record assumed. -/
theorem phased_exists_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ c : Links.Crossing I w j row ω, ∀ c', phasedCost hPF hp hMoment hμ I w j row ω c ≤ phasedCost hPF hp hMoment hμ I w j row ω c' := by
  exact Proofs.PilotPorts.phased_exists_minimum hPF hp hMoment hμ I w j row ω hne

end AhlbergHoffman.Strict.R415.Closure
