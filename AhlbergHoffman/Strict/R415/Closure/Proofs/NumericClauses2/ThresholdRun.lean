/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages
import Mathlib.Tactic

/-! # Every run of the source schedule is past the source threshold

The source schedule's threshold is `(div, max 1 bound)` with `bound` the epsilon-choice of the
threshold predicate (`sourceInitialThreshold`). When the predicate is satisfiable (`source_threshold_exists`), the
choice satisfies it; a run of the schedule has `bound ≤ max 1 bound ≤ n` and `div ∣ n`, its
plan is the source plan and its constants are its own, so the predicate's conclusion holds for
it: the frame-size bounds, the local-comparison threshold and every `sourceScale` clause for
both orientations (`sourceThreshold_run`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Every run of the source schedule satisfies the conclusion of the threshold predicate.** -/
theorem sourceThreshold_run
    (hChoice : ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (C c₀ : ℝ),
      0 < C → 0 < c₀ → ∃ N : ℕ, sourceThresholdPredicate hPF hp hMoment hμ f r C c₀ N)
    (I : Run P p (sourceOrderedData hPF hp hMoment hμ).schedule) :
    100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ) ∧
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) ≤ (I.plan.g.s : ℝ) / 1000 ∧
      (Recipes.Integrator.LocalComparison.scaleThreshold I.plan : ℕ) ≤ (I.n : ℕ) ∧
      ∀ o, sourceScale (F := F) I o ((sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o)
        ((sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o) := by
  have hspec := Classical.epsilon_spec (hChoice I.f I.request I.C I.c₀ I.hC I.hc₀)
  have hlarge : max 1 (Classical.epsilon
      (sourceThresholdPredicate hPF hp hMoment hμ I.f I.request I.C I.c₀)) ≤ (I.n : ℕ) :=
    I.large
  have hN : Classical.epsilon
      (sourceThresholdPredicate hPF hp hMoment hμ I.f I.request I.C I.c₀) ≤ (I.n : ℕ) :=
    (le_max_right _ _).trans hlarge
  exact hspec.2 _ I rfl HEq.rfl rfl rfl hN I.divisible

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2
