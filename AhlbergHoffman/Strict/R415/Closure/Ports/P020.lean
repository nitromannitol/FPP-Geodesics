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
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- For a plan with at least two links, the phased slot link of `Links.primaryLink o` at `i` is the phased infimum of the primary world of orientation `o` at row `(i + 1/2) s`, stated for the actual phased objects, with no input record assumed. -/
theorem phased_X_primaryLink (I : Run P p S) (hlinks : 2 ≤ (I.plan.links : ℕ)) (o : Fin 2) (i : ℤ) :
    phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i = fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) i (((i : ℝ)+1/2)*(I.plan.g.s : ℝ)) ω).toReal := by
  have ho : Links.templateOrientation I (Links.primaryLink I o) = o := by
    apply Fin.ext
    change (o.val % (I.plan.links : ℕ)) % 2 = o.val
    rw [Nat.mod_eq_of_lt (o.isLt.trans_le hlinks), Nat.mod_eq_of_lt o.isLt]
  unfold phasedX
  rw [ho]

end AhlbergHoffman.Strict.R415.Closure
