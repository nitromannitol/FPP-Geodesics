/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Providers.StageA.StrictConvexShapeNormOfNoAtoms
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumPos
public import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumUpper
public import AhlbergHoffman.Strict.Statements.Main.Contraction

/-!
# Proof of `AhlbergHoffman.Strict.strictConvex_shapeNorm_of_noAtoms`

`StageA.strictConvex_shapeNorm_of_noAtoms_of_bounds_of_contraction`, applied to the two road bounds
and the contraction property.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNormOfNoAtoms

/-- Strict convexity of the limit shape for atomless i.i.d. weights with a finite `p`-th moment, `p > 1`. -/
theorem strictConvex_shapeNorm_of_noAtoms
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  AhlbergHoffman.Strict.Providers.StageA.strictConvex_shapeNorm_of_noAtoms_of_bounds_of_contraction
    AhlbergHoffman.Strict.le_roadInfimum AhlbergHoffman.Strict.roadInfimum_nonneg_le
    AhlbergHoffman.Strict.contraction_property P F hNoAtoms hPF p hp hMoment μ hμ

end AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNormOfNoAtoms
