/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Closure.Defs.SourceDesign

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
 {F : Measure ℝ≥0} [IsProbabilityMeasure F] {S : Schedule μ}
 (hPF : IsIIDWeights P F) (hp : 1 < p)
 (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
/-- A measurable event bounding all candidate minima in the length box. -/
def sourceCutEvent (D : AccessDesign) (I : Run P p S) (o : Fin 2) (R : ℕ) (lam : ℝ) : Set I.Ω :=
  {ω | ∀ c ∈ cellBox (0,0) R,
    (RealizedAccess.markError hPF hp hMoment hμ D I o c ω : ℝ) ≤
      lam * (I.n : ℝ) / gaugeNorm D I}

end AhlbergHoffman.Strict.R415.Closure
