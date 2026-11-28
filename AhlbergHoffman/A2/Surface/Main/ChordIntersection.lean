-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Providers.ChordIntersection

/-!
# Corollary 1.2 (a): the geodesic meets the chord in `o(|v|)` points on average

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 142 (the chord
`[0, v] := {tv : 0 ≤ t ≤ 1}`) and lines 144–148 (Corollary 1.2 (a): "As `|v| → ∞` in `ℤ² \ {0}`:
`E|Geo(0,v) ∩ [0,v]| = o(|v|)`"). See `docs/A2-SURFACE.md`.

`|Geo(0, v) ∩ [0, v]|` is the number of vertices of the geodesic on the chord (the proof counts
lattice points, line 1157). The vertices of `Geo(0, v)` are the vertices of the geodesic walks from
`0` to `v`; almost surely there is exactly one (T3).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Corollary 1.2 (a)** (A2-final 144–148). Under A2, `E|Geo(0, v) ∩ [0, v]| = o(|v|)` as
`|v| → ∞`. -/
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.ChordIntersection.geodesic_chord_intersection P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
