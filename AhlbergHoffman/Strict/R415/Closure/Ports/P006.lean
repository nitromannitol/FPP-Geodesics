/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
/-- The phased gauge reads at most four phase keys, stated for the actual phased objects, with no input record assumed. The phased reference can use three adjacent columns. -/
theorem card_phasedPhaseKeys
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (I : Run P p S) (l : I.Λ) :
    (phasedPhaseKeys I l).card ≤ 4 := by
  unfold phasedPhaseKeys
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  exact Nat.add_le_add_left (Finset.card_image_le.trans Finset.card_le_three) 1

end AhlbergHoffman.Strict.R415.Closure
