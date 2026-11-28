/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Scale
import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Tactic

/-! # The length constant of the extraction

The extraction is applied separately to every template.

* `one_le_lengthConstant`: the geodesic-length factor `lengthConstant P F μ p` (`4 m₁/ε₀ + 1`,
  or `1` when it is unavailable) is at least `1`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem one_le_lengthConstant (P : Measure Config) (F : Measure ℝ≥0) (μ : PlaneNorm) (p : ℝ) :
    1 ≤ lengthConstant P F μ p := by
  unfold lengthConstant
  split_ifs with h
  · obtain ⟨_, _, _, _, _, hε, -⟩ := h.choose_spec
    have hm : 0 ≤ meanWeight F := integral_nonneg fun t => t.coe_nonneg
    have : 0 ≤ 4 * meanWeight F / h.choose := by positivity
    linarith
  · exact le_rfl

end AhlbergHoffman.Strict.R415.Recipes.Extraction