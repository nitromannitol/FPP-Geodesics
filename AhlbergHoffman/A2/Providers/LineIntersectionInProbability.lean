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
# Proof of `AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability`

The theorem is `PartC.tendsto_line_intersection_probability`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Providers.LineIntersectionInProbability

/-- **Intersection with the line, in probability.** Under A2, `|Geo(0, v) ∩ L_{0,v}| / |v| → 0` in
probability as `|v| → ∞`: for every `ε > 0`, `P(|Geo(0, v) ∩ L_{0,v}| > ε|v|) → 0`. -/
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) :=
  PartC.tendsto_line_intersection_probability P hP ε hε

end AhlbergHoffman.A2.Providers.LineIntersectionInProbability
