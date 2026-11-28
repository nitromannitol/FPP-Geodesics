-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Statements.Percolation.BondCriticalProb
public import Mathlib.Analysis.SpecialFunctions.Exp
public import AhlbergHoffman.Strict.Providers.Percolation.SubcriticalRadius

/-!
# `measure_clusterRadius_ge_le`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:39,63-76 (T3, cluster-radius form).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Subcritical exponential radius decay, with the source's prefactor one. -/
theorem measure_clusterRadius_ge_le (q : unitInterval)
    (hq : (q : ℝ) < CurvatureVariance.bondCriticalProb 1) :
    ∃ ψ : ℝ, 0 < ψ ∧ ∀ K : ℕ, 1 ≤ K →
      setBernoulli (Set.univ : Set (CurvatureVariance.Edge 1)) q
        {S | ∃ x : CurvatureVariance.Vertex 1,
          (CurvatureVariance.openGraph 1 S).Reachable 0 x ∧
          (K : ℝ) ≤ ‖x‖} ≤ ENNReal.ofReal (Real.exp (-ψ * K)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Percolation.SubcriticalRadius.measure_clusterRadius_ge_le q hq
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
