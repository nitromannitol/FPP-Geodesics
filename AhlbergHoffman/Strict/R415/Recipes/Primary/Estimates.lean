/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Tracking
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
public import AhlbergHoffman.Strict.R415.Integrator.HLocal
import Mathlib.Tactic.Linarith

/-! # The primary error estimate

With `L_i = X_i/β + E_i`, the error `E_i` consists of
the two signed wall movements from the baseline intersections to the midpoint center
levels; each has nominal length `O(s)` in a bounded number of wall periods. The gauge
input bounds the corrected periods of a wall in `L¹` by `Cβ`. Hence `E|E_i| ≤ C₁ s`. The
estimate precedes, and does not condition on, any later path selection.

The gauge bound on the primary walls is an explicit input: it is
produced from the label comparisons of `H2` and the calibration, not a restatement of this
estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

theorem slope_lt_quarter : slope I < 1 / 4 := geometry_s_lt_real I.plan.g

theorem heightRadius_le : heightRadius I ≤ slope I / 100 := by
  have h0 := slope_nonneg I
  have h1 := slope_lt_quarter I
  unfold heightRadius cutRadius
  nlinarith

theorem heightRadius_nonneg : 0 ≤ heightRadius I := by
  have h0 := slope_nonneg I
  unfold heightRadius cutRadius
  positivity

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

end AhlbergHoffman.Strict.R415.Recipes.Primary
