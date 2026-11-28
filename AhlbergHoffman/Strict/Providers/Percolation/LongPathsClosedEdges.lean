/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Paths.ClosedEdges

/-! # Uniform density of closed edges in Bernoulli paths -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.Providers.Percolation.LongPathsClosedEdges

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
  by exact AhlbergHoffman.Strict.Percolation.measure_longPaths_fewClosed_le q hq

end AhlbergHoffman.Strict.Providers.Percolation.LongPathsClosedEdges
