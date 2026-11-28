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
# Proof of `AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound`

The theorem is `PartC.tendsto_line_intersection_of_lowerBound`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Providers.LineIntersectionOfLowerBound

/-- **Intersection with the line under a positive lower bound.** Under A2, if `P(ω_e ≥ a₀) = 1` for a
constant `a₀ > 0`, then `E|Geo(0, v) ∩ L_{0,v}| = o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  PartC.tendsto_line_intersection_of_lowerBound P hP a₀ ha₀ hlow

end AhlbergHoffman.A2.Providers.LineIntersectionOfLowerBound
