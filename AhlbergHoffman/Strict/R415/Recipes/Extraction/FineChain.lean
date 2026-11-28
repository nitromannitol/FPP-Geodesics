/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Geodesic
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Marked
public import AhlbergHoffman.Strict.R415.Recipes.Access.H3
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Thin

/-! # The H4 clause of a run with the marked set, rows and tail constructed

This covers fine directions, rows and regular links, and the tail functional.

The H4 clause of a run from the long geodesic holds with:

* the marked set and the rows no longer inputs: they are `markedSet` and
  `pieceRows` of a fine exit partition of the geodesic, and their five clauses
  follow from `fine_direction_bounds` (extreme-point modulus) and the hysteresis
  bounds of `Marked.lean`; `fineSlack`, `fineCountBound`, `fineLengthBound`,
  `rowVariationBound`, `badFineBound`, `rowSizeBound` are the explicit bounds;
* the tail clause read through the access recipe `Access.tailOf θ I Y E` with
  `Access.le_selectedTail` and the monotonicity of the tail charge, for the SAME thin
  shape `θ`, once the record's tunnel and cut-error values are dominated by the access
  fields at the pieces' sites;
* the admissibility of the halo-retained (site, type) list for `θ` no longer an
  input: it follows (Thin.lean) from the cone margin `κ'` of the good
  displacements in `E`-coordinates, sites within `ρs` of their cuts and the plan-level
  conditions `hθh, hHord, hHlow, hbox0, hbox1, hm₀, hc0, hvisit` on `θ`.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open Integrator

/-- The fine metric slack `e_n + R₀`: the all-pairs deficit plus the rounding of both
endpoints of a fine interval. -/
def fineSlack (μ : PlaneNorm) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n α : ℝ) : ℝ :=
  (n ^ α + 2 * muMax μ) + 4 * muMax μ * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    Geometry.frameStepBound φ

/-- A bound for the number of fine intervals of a walk of length `≤ Klen‖z‖₁`. -/
def fineCountBound (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n Klen L ϱ : ℝ) : ℝ :=
  Geometry.frameStepBound φ * (Klen * L) / (n * ϱ) + 1

/-- The norm-length bound `N + (excess + e'M)/n`. -/
def fineLengthBound (N excess e' Mb n : ℝ) : ℝ := N + (excess + e' * Mb) / n

/-- The bound for the number of bad fine intervals. -/
def badFineBound (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (εf N cμ ϱ : ℝ) : ℝ :=
  εf * N / (cμ * ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) + 1

/-- The hysteresis-variation bound. -/
def rowVariationBound (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (σ bb εy Sb s cμ εf N : ℝ) : ℝ :=
  (1 + σ / (bb - σ / 2)) *
    (εy * Sb + (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ * (εf * N) + σ / 2) / σ

/-- The row-size bound of a walk of length `≤ Klen‖z‖₁` in the box. -/
def rowSizeBound (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (s σ bb n Klen L : ℝ) : ℝ :=
  ((s + 1) * (Geometry.frameStepBound φ / n * (Klen * L)) + bb) / σ

end AhlbergHoffman.Strict.R415.Recipes.Extraction
