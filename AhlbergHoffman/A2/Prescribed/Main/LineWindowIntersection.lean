/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartC.LineCountAux
public import AhlbergHoffman.A2.PartC.LineCountAux.Window
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundCount
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundMoment
public import AhlbergHoffman.A2.Core
public import Mathlib.Analysis.Convex.Segment
public import AhlbergHoffman.A2.Prescribed.Main.MidpointDecay

/-!
# Proof of `AhlbergHoffman.A2.geodesic_line_window_intersection`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/LineWindowIntersection.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open AhlbergHoffman.A2.PartC

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 1.2 (b), first part**. Under A2, for every fixed `M`,
`E|Geo(0, v) ∩ L_{0,v} ∩ K_{M|v|}| = o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  by exact tendsto_line_window_intersection_of_uniform P hP M (midpoint_decay P hP).2

end AhlbergHoffman.A2.Prescribed.Main
