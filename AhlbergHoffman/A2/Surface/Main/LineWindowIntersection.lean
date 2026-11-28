-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Providers.LineWindowIntersection

/-!
# Corollary 1.2 (b), first part: fixed windows of the straight line

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 80
(`K_R := [-R, R]² ∩ ℤ²`), line 142 (the line `L_{0,v} := {tv : t ∈ ℝ}`) and lines 146 and 149
(Corollary 1.2 (b): "for every fixed `M < ∞`, `E|Geo(0,v) ∩ L_{0,v} ∩ K_{M|v|}| = o(|v|)`"). See
`docs/A2-SURFACE.md`. The second claim of (b) has its own hypothesis and is the separate anchor
`geodesic_line_intersection_of_lowerBound`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Corollary 1.2 (b), first part** (A2-final 146, 149). Under A2, for every fixed `M`,
`E|Geo(0, v) ∩ L_{0,v} ∩ K_{M|v|}| = o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.LineWindowIntersection.geodesic_line_window_intersection P hP M
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
