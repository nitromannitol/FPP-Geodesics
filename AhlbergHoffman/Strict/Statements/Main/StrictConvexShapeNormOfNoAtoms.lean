-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNormOfNoAtoms

/-!
# `strictConvex_shapeNorm_of_noAtoms`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:18-25,428-430 (atomless specialization).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Atomless first target; no percolation result is a premise. -/
theorem strictConvex_shapeNorm_of_noAtoms
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Main.StrictConvexShapeNormOfNoAtoms.strictConvex_shapeNorm_of_noAtoms P F hNoAtoms hPF p hp hMoment μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
