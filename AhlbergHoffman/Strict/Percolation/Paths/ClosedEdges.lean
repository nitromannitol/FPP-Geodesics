/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Paths.LatticeCosts
public import AhlbergHoffman.Strict.Percolation.Weights.Indicators

/-! # Long self-avoiding Bernoulli paths have many closed edges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.Percolation

/-- The cost in zero-one closed-edge weights counts closed darts, with multiplicity. -/
theorem walkCost_closedWeights (S : Set (CurvatureVariance.Edge 1))
    {x y : CurvatureVariance.Vertex 1} (γ : (CurvatureVariance.latticeGraph 1).Walk x y) :
    CurvatureVariance.walkCost (closedWeights S) γ =
      ((γ.darts.filter fun d => (⟨d.edge, d.edge_mem⟩ : CurvatureVariance.Edge 1) ∉ S).length : ℝ≥0) := by
  unfold CurvatureVariance.walkCost closedWeights closedWeight
  induction γ.darts with
  | nil => simp
  | cons d l ih =>
    by_cases hd : (⟨d.edge, d.edge_mem⟩ : CurvatureVariance.Edge 1) ∈ S <;>
      simp [hd, ih, add_comm]

/-- The uniform closed-edge estimate for Bernoulli percolation. -/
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
          ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  have h0 : closedLaw q {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
    rw [closedLaw_zero]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hq, lt_of_le_of_lt q.2.1 hq⟩
  obtain ⟨θ, c, C, hθ, hc, hC, hbound⟩ := measure_longPaths_lattice_cost_lt_le (closedLaw q) h0
  refine ⟨θ, c, C, hθ, hc, hC, fun V m hm => ?_⟩
  let P : Measure (CurvatureVariance.Config 1) :=
    Measure.infinitePi (fun _ : CurvatureVariance.Edge 1 => closedLaw q)
  have hP : CurvatureVariance.IsIIDWeights P (closedLaw q) :=
    ⟨iIndepFun_infinitePi (fun _ => measurable_id),
      fun e => (measurePreserving_eval_infinitePi (fun _ : CurvatureVariance.Edge 1 => closedLaw q) e).hasLaw⟩
  have hsub : {S : Set (CurvatureVariance.Edge 1) | ∃ x ∈ V,
      ∃ y : CurvatureVariance.Vertex 1, ∃ γ : (CurvatureVariance.latticeGraph 1).Walk x y,
        γ.IsPath ∧ m ≤ γ.length ∧
        ((γ.darts.filter fun d => (⟨d.edge, d.edge_mem⟩ : CurvatureVariance.Edge 1) ∉ S).length : ℝ)
          < θ * γ.length} ⊆
      closedWeights ⁻¹' {ω : CurvatureVariance.Config 1 | ∃ x ∈ V,
        ∃ y : CurvatureVariance.Vertex 1, ∃ γ : (CurvatureVariance.latticeGraph 1).Walk x y,
          γ.IsPath ∧ m ≤ γ.length ∧ (CurvatureVariance.walkCost ω γ : ℝ) < θ * γ.length} := by
    rintro S ⟨x, hx, y, γ, hγ, hlen, hcount⟩
    refine ⟨x, hx, y, γ, hγ, hlen, ?_⟩
    rw [walkCost_closedWeights]
    exact_mod_cast hcount
  calc setBernoulli _ q _ ≤ setBernoulli _ q (closedWeights ⁻¹' _) := measure_mono hsub
    _ ≤ ((setBernoulli _ q).map closedWeights) _ :=
      Measure.le_map_apply measurable_closedWeights.aemeasurable _
    _ = P _ := by rw [map_closedWeights]
    _ ≤ _ := hbound P hP V m hm

end AhlbergHoffman.Strict.Percolation
