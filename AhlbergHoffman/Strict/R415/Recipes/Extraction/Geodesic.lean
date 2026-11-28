/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Skeleton
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Assembly

/-! # The H4 clause of a run from the long geodesic of the metric event

`badCount_le`: the bad pieces are few, `c n |B₀| ≤ total + e m` with `m ≤ CN/K`.
`targetColumn_eq`: the target column does not depend on the
geodesic.

The H4 clause of a run follows once, for every realization in the metric event and the
cut event, every template and every geodesic of the metric
event, one is given

* the selected cuts at the maximal `K`-exit chain of the geodesic (access);
* a marked set and rows with forward progress, constant rows across unmarked
  neighbours and the row bounds (the fine-direction and hysteresis analysis);
* the per-piece comparisons from other parts, for the pieces of
  `geodesicSkeleton` (link minima: integrator; tunnel, gauges, tail: access).
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The target column only depends on the endpoint. -/
theorem targetColumn_eq (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) :
    targetColumn φ n γ = ⌊φ ((1 / n) • toPlane z) 0 + 1 / 2⌋ := by
  unfold targetColumn
  rw [Geometry.walkCoordinates_natCast, SimpleGraph.Walk.getVert_length]

/-- **Few bad pieces.** -/
theorem badCount_le (K : PieceSkeleton) {J q Cj : ℕ} {n ε c total A V Rmax : ℝ}
    (hK : K.Bounds J q Cj n ε c total A V Rmax) (hcn : 0 < c * n) (hε : 0 ≤ ε * n) :
    (K.bad.card : ℝ) ≤ (total + ε * n * K.m) / (c * n) := by
  have h := Geometry.bad_piece_count_bound (range K.m) K.bad hK.bad_subset K.raw hε hK.raw_bad
    (fun i hi => by have := hK.raw_lower i hi; linarith) hK.raw_total
  rw [card_range] at h
  rw [le_div_iff₀ hcn]
  linarith

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

end AhlbergHoffman.Strict.R415.Recipes.Extraction
