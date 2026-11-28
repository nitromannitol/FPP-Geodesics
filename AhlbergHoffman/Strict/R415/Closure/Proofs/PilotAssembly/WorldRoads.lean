/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Output.Roads
import Mathlib.Tactic

/-! # The world-road inputs of the actual record

`Integrator.WorldRoadInputs` reads only the output field, and the actual record's output is the
localized output at the ordered radius, the same as that of `Output.localFields` for any recipe
data. `Output.worldRoadInputs_aligned` (whose tracking and input-radius
constants are the ones `OrderedNumeric` bounds) therefore supplies it.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The actual record satisfies the world-road inputs**, by `Output.worldRoadInputs_aligned` at the
ordered tracking constant and input radius. -/
theorem worldRoadInputs_fieldsAt
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
    (hside : ∀ I : Run P p (sourceSchedule hPF hp hMoment hμ t), Closure.Improvement.Side I)
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) :
    WorldRoadInputs (F := F) I (fieldsAt hPF hp hMoment hμ I) := by
  obtain ⟨-, -, h3, -, -, -, -, h8, -, -, -, -, h13, -, h15⟩ := hnumeric
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Closure.Output.worldRoadInputs_aligned hPF hp hMoment hμ (F := F)))
  obtain ⟨hH, hCnet, -⟩ := h3 I.f I.request
  have hH' : I.plan.H = 66 := hH
  have hCnet' : I.plan.Cnet = 100 := hCnet
  obtain ⟨hr64, -⟩ := h8 I.f
  obtain ⟨-, -, -, -, hCTr, hROut, -, -, -, -, -, -, -, -, -, hK⟩ := h15 I.f I.request
  obtain ⟨κ, -⟩ := h13 I.f I.request 0
  have hRr : radiusAt hPF hp hMoment hμ I.f = (orderedData hPF hp hMoment hμ).radius I.f :=
    max_eq_right hr64
  let D : RecipeData I κ (radiusAt hPF hp hMoment hμ I.f) (le_max_left _ _) :=
    ⟨fun _ _ _ => 0, fun _ _ => 0, ⟨∅, ∅, fun _ => 0, 0, 0, 0, 0⟩⟩
  have h := hspec _ I (hside I) hK (radiusAt hPF hp hMoment hμ I.f) (le_max_left _ _) D (by
      show Classical.choose (Closure.Output.worldRoadInputs_aligned hPF hp hMoment hμ (F := F))
        I.f I.plan.H I.plan.Cnet ≤ I.constants.CTr
      rw [hH', hCnet']
      exact hCTr) (by
      rw [hH', hRr]
      exact hROut)
  exact ⟨h.measurable_rule, h.tracking, h.locality, h.covariance, h.finite_period_mean⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly
