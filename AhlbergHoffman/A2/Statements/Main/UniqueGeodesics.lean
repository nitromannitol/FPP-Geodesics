/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.Shape.Spine

/-!
# Positive weights and unique geodesics under A2

Almost surely every edge weight is positive and there is a unique geodesic between any two points
`x` and `y`, as Ahlberg and Hoffman note. The proofs are in `AhlbergHoffman.A2.Shape.Spine`.

The conclusion is exactly that of the A1 theorem `ae_pos_and_existsUnique_geodesic`. Minimal
hypotheses: `ShapeHypotheses` and A2 (iv).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Positive weights and unique geodesics**: under the shape hypotheses and no ties, almost surely
all weights are positive and any two points are joined by exactly one geodesic walk. -/
theorem ae_pos_and_existsUnique_geodesic_of_shapeHypotheses (P : Measure Config)
    [IsProbabilityMeasure P] (hP : ShapeHypotheses P) (hties : HasNoTies P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p :=
  by exact Spine.ae_pos_and_existsUnique_geodesic_of_shapeHypotheses P hP hties

/-- **Unique geodesics under A2**: the conclusion of the A1 theorem
`ae_pos_and_existsUnique_geodesic`. -/
theorem ae_pos_and_existsUnique_geodesic_of_assumptionA2 (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p :=
  by exact ae_pos_and_existsUnique_geodesic_of_shapeHypotheses P hP.toShapeHypotheses hP.noTies

end AhlbergHoffman.A2
