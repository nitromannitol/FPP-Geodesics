/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Context

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
 {F : Measure ℝ≥0} [IsProbabilityMeasure F] {S : Schedule μ}
 (hPF : IsIIDWeights P F) (hp : 1 < p)
 (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
/-- A strip containing both wall records, arms, and all marked gauge supports. -/
def linkColumnRadius (I : Run P p S) : ℕ := 4 * Improvement.phasedRadius I + 3 + 32

end AhlbergHoffman.Strict.R415.Closure
