/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Schedule
public import AhlbergHoffman.Strict.R415.Recipes.Access.H3
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Side
public import AhlbergHoffman.Strict.R415.Recipes.Output.Replacement

/-! # The actual side conditions admit common uniform bounds

All premises in the plan records below are purely numeric or deterministic
geometry conditions, fixed before the input roads. Access and extraction
read the same `Plan.thinShape`. Moduli and scale bounds precede every
arbitrary preexisting threshold, as required by `UniformBounds`.
No gauge, link, collection or replacement estimate occurs in a side record.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}

variable (K : FlatFace μ → Constants) (B : (f : FlatFace μ) → Request (K f) → Plan f)

/-- The phase divisor is positive; its factors are positive rational denominators. -/
theorem phaseDivisor_pos {f : FlatFace μ} (b : Plan f) : 0 < Primary.phaseDivisor b := by
  unfold Primary.phaseDivisor Primary.wallDenominator
  positivity

end AhlbergHoffman.Strict.R415.Integrator
