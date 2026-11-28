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
public import AhlbergHoffman.A2.PartC

/-!
# Proof of `AhlbergHoffman.A2.geodesic_chord_intersection`

The theorem is `PartC.tendsto_chord_intersection`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Providers.ChordIntersection

/-- **Intersection with the chord.** Under A2, `E|Geo(0, v) ∩ [0, v]| = o(|v|)` as
`|v| → ∞`. -/
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  PartC.tendsto_chord_intersection P hP

end AhlbergHoffman.A2.Providers.ChordIntersection
