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
public import AhlbergHoffman.A2.PartC

/-!
# Proof of `AhlbergHoffman.A2.geodesic_line_window_intersection`

The theorem is `PartC.tendsto_line_window_intersection`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Providers.LineWindowIntersection

/-- **Intersection with windows of the line.** Under A2, for every fixed `M`,
`E|Geo(0, v) ∩ L_{0,v} ∩ K_{M|v|}| = o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  PartC.tendsto_line_window_intersection P hP M

end AhlbergHoffman.A2.Providers.LineWindowIntersection
