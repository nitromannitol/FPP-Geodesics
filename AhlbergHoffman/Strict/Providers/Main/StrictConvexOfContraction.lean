/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Providers.StageA.StrictConvexOfContraction
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumPos
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumUpper

/-!
# Proof of `AhlbergHoffman.Strict.strictConvex_of_contraction`

The conditional theorem `StageA.strictConvex_of_contraction_of_bounds`, applied to the two road
bounds `le_roadInfimum` and `roadInfimum_nonneg_le`. The contraction property remains a hypothesis
of the statement.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Providers.Main.StrictConvexOfContraction

/-- Strict convexity of the limit shape from the contraction property, using the two road
bounds. -/
theorem strictConvex_of_contraction
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (hContraction : ContractionProperty P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  AhlbergHoffman.Strict.Providers.StageA.strictConvex_of_contraction_of_bounds
    AhlbergHoffman.Strict.le_roadInfimum AhlbergHoffman.Strict.roadInfimum_nonneg_le
    P F hPF p hp hMoment hAtom μ hμ hContraction

end AhlbergHoffman.Strict.Providers.Main.StrictConvexOfContraction
