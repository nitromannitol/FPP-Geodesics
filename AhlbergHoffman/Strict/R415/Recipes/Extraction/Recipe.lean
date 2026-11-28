/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Inputs
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Side
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Orientation

/-! # The template environments of the extraction

The extraction is applied separately to every template.

* `measurable_templateEnv`: every template environment is measurable;
* `map_templateEnv`: every template environment has the iid law `P` under `I.Q F`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem measurable_templateEnv (I : Run P p S) (a : Fin (I.plan.links : ℕ)) :
    Measurable (templateEnv I a) :=
  World.measurable_environment _ _

/-- Every template environment has the iid law `P` under `I.Q F`. -/
theorem map_templateEnv (hPF : IsIIDWeights P F) (I : Run P p S) (a : Fin (I.plan.links : ℕ)) :
    (I.Q F).map (templateEnv I a) = P := by
  have h := World.map_environment (U := I.U) (d := I.periods) (m := I.plan.phaseSize) F
    (Gauges.retained I (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0))
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0)
  rw [← World.iid_eq_product hPF] at h
  exact h

/-! ### The oriented recipe

Every template extracts toward the flat endpoint of its orientation
(`orientEnd I.f (templateOrientation I a)`) in the link frame of that orientation, and the
cut event contains, for every template,
the metric event of its own environment toward its own endpoint. -/

end AhlbergHoffman.Strict.R415.Recipes.Extraction
