/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Main

/-!
# Proof of the contraction property

Proof of `AhlbergHoffman.Strict.contraction_property` for the road-class infimum: it is
`AhlbergHoffman.Strict.R415.Closure.contraction_property_closure`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Providers.Main.Contraction

/-- The contraction property of the road-class infimum, under the hypotheses of strict
convexity. -/
theorem contraction_property
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ContractionProperty P μ :=
  AhlbergHoffman.Strict.R415.Closure.contraction_property_closure P F hPF p hp hMoment hAtom μ hμ

end AhlbergHoffman.Strict.Providers.Main.Contraction
