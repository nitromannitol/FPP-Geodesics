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
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Strict.Providers.Interfaces.AssumptionA1OfNoAtomsMoment

/-!
# `assumptionA1_of_noAtoms_moment`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:93-98 (Lemma 3.1(a)); A1 law comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- The moment condition supplies exactly the existing atomless A1 package. -/
theorem assumptionA1_of_noAtoms_moment
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    AssumptionA1 P :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Interfaces.AssumptionA1OfNoAtomsMoment.assumptionA1_of_noAtoms_moment P F hNoAtoms hPF p hp hMoment
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
