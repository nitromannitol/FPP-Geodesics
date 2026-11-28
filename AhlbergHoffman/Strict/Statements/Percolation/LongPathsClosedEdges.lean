-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Statements.Percolation.BondCriticalProb
public import Mathlib.Analysis.SpecialFunctions.Exp
public import AhlbergHoffman.Strict.Providers.Percolation.LongPathsClosedEdges

/-!
# `measure_longPaths_fewClosed_le`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:61-76 (Lemma 2.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- One event controls every self-avoiding path length at least `m`. -/
theorem measure_longPaths_fewClosed_le (q : unitInterval)
    (hq : (q : ℝ) < CurvatureVariance.bondCriticalProb 1) :
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
      ∀ (V : Finset (CurvatureVariance.Vertex 1)) (m : ℕ), 1 ≤ m →
        setBernoulli (Set.univ : Set (CurvatureVariance.Edge 1)) q
          {S | ∃ x ∈ V, ∃ y : CurvatureVariance.Vertex 1,
            ∃ γ : (CurvatureVariance.latticeGraph 1).Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              ((γ.darts.filter fun d => (⟨d.edge, d.edge_mem⟩ :
                CurvatureVariance.Edge 1) ∉ S).length : ℝ) < θ * γ.length} ≤
          ENNReal.ofReal (C * V.card * Real.exp (-c * m)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Percolation.LongPathsClosedEdges.measure_longPaths_fewClosed_le q hq
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
