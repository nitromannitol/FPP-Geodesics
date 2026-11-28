/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
 {F : Measure ℝ≥0} [IsProbabilityMeasure F] {S : Schedule μ}
 (hPF : IsIIDWeights P F) (hp : 1 < p)
 (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
/-- Even sparse spacing beyond every test and envelope support. -/
def corridorSpacing (D : AccessDesign) (H : ℕ) : ℕ+ :=
  ⟨200*(RealizedAccess.testRadius D H+1), by positivity⟩

/-- The finite-phase specialization of the actual local reward. -/
def rewardTemplate (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ν : Fin (2*RealizedAccess.testRadius D I.plan.H+1) → Fin (I.plan.phaseSize : ℕ))
    (z : Site) (t : Fin D.τ) (ω : I.Ω) : ℝ≥0 :=
  RealizedAccess.reward hPF hp hMoment hμ D I o z t
    (withPhases I (indexedTemplate I (RealizedAccess.keys I o
      (RealizedAccess.testRadius D I.plan.H) (siteVec z)) ν) ω)

end AhlbergHoffman.Strict.R415.Closure
