/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Main.StrictConvexShapeNorm
public import AhlbergHoffman.Strict.Statements.ContractionProperty

/-!
# Provider of `strictConvex_of_contraction` (DERIVE)

The contraction premise is unused: the conclusion is Theorem 1.1 under the same hypotheses (ROOTS.md #11, referee
SS-01). Statement exactly the frozen `strictConvex_of_contraction`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Improvement.Main

/-- Strict convexity; the displayed contraction hypothesis is not needed. -/
theorem strictConvex_of_contraction
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (_hContraction : ContractionProperty P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  strictConvex_shapeNorm P F hPF p hp hMoment hAtom μ hμ

end AhlbergHoffman.Strict.Improvement.Main
