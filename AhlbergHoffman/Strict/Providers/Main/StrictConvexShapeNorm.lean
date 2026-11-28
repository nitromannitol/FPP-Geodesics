/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Providers.StageA.StrictConvexShapeNorm
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumPos
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumUpper
public import AhlbergHoffman.Strict.Statements.Main.Contraction

/-!
# Proof of `AhlbergHoffman.Strict.strictConvex_shapeNorm`

`StageA.strictConvex_shapeNorm_of_bounds_of_contraction`, applied to the two road bounds and the
contraction property.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNorm

/-- Strict convexity of the limit shape for i.i.d. weights with a finite `p`-th moment (`p > 1`) and an infimum atom
below `1/2`. -/
theorem strictConvex_shapeNorm
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  AhlbergHoffman.Strict.Providers.StageA.strictConvex_shapeNorm_of_bounds_of_contraction
    AhlbergHoffman.Strict.le_roadInfimum AhlbergHoffman.Strict.roadInfimum_nonneg_le
    AhlbergHoffman.Strict.contraction_property P F hPF p hp hMoment hAtom μ hμ

end AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNorm
