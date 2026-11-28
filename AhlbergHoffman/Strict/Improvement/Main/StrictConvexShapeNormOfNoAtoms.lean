/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Main.StrictConvexShapeNorm

/-!
# Provider of `strictConvex_shapeNorm_of_noAtoms` (DERIVE)

Source: Part V, Section 1 ("an atomless marginal satisfies the atom hypothesis automatically"): the singleton
`{weightEssInf F}` has mass `0 < 1/2`. Statement exactly the frozen `strictConvex_shapeNorm_of_noAtoms`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.Main

/-- Strict convexity for an atomless marginal. -/
theorem strictConvex_shapeNorm_of_noAtoms
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} := by
  refine strictConvex_shapeNorm P F hPF p hp hMoment ?_ μ hμ
  rw [measure_singleton]
  norm_num

end AhlbergHoffman.Strict.Improvement.Main
