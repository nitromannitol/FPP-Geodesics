/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Radius.Basic

/-! # Subcritical decay of the cluster radius -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Providers.Percolation.SubcriticalRadius

/-- Subcritical exponential radius decay, with prefactor one. -/
theorem measure_clusterRadius_ge_le (q : unitInterval)
    (hq : (q : ℝ) < CurvatureVariance.bondCriticalProb 1) :
    ∃ ψ : ℝ, 0 < ψ ∧ ∀ K : ℕ, 1 ≤ K →
      setBernoulli (Set.univ : Set (CurvatureVariance.Edge 1)) q
        {S | ∃ x : CurvatureVariance.Vertex 1,
          (CurvatureVariance.openGraph 1 S).Reachable 0 x ∧
          (K : ℝ) ≤ ‖x‖} ≤ ENNReal.ofReal (Real.exp (-ψ * K)) :=
  by exact AhlbergHoffman.Strict.Percolation.measure_clusterRadius_ge_le q hq

end AhlbergHoffman.Strict.Providers.Percolation.SubcriticalRadius
