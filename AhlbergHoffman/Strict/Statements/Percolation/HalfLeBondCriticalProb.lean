-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Statements.Percolation.BondCriticalProb
public import AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb

/-!
# `half_le_bondCriticalProb`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:39 (Harris lower half); author ruling S2 decision 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Harris's lower bound for the planar bond threshold, as required by Theorem 1. -/
theorem half_le_bondCriticalProb :
    (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb.half_le_bondCriticalProb
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
