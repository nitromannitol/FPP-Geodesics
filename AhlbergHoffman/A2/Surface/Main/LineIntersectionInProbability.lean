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
public import AhlbergHoffman.A2.Providers.LineIntersectionInProbability

/-!
# Corollary 1.2 (c): the whole line, in probability

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 142 (the line
`L_{0,v} := {tv : t ∈ ℝ}`) and lines 146 and 150 (Corollary 1.2 (c): "`|Geo(0,v) ∩ L_{0,v}|/|v| → 0`
in `P`-probability without any positive lower bound on `ω_e`"). See `docs/A2-SURFACE.md`.

Convergence in probability is written with a fixed `ε > 0`: `P(|Geo(0,v) ∩ L_{0,v}| > ε|v|) → 0`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Corollary 1.2 (c)** (A2-final 146, 150). Under A2, `|Geo(0, v) ∩ L_{0,v}| / |v| → 0` in
probability as `|v| → ∞`: for every `ε > 0`, `P(|Geo(0, v) ∩ L_{0,v}| > ε|v|) → 0`. -/
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.LineIntersectionInProbability.geodesic_line_intersection_tendsto_probability P hP ε hε
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
