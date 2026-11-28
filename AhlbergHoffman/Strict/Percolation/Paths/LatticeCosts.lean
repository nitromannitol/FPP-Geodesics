/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Paths.Tails

/-! # The uniform path-cost estimate on FPPVariance's planar lattice -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Percolation

/-- The uniform cost estimate transfers along the fixed planar graph isomorphism. -/
theorem measure_longPaths_lattice_cost_lt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1)) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ (P : Measure (CurvatureVariance.Config 1)) [IsProbabilityMeasure P],
        CurvatureVariance.IsIIDWeights P F →
        ∀ (V : Finset (CurvatureVariance.Vertex 1)) (m : ℕ), 1 ≤ m →
          P {ω | ∃ x ∈ V, ∃ y : CurvatureVariance.Vertex 1,
            ∃ γ : (CurvatureVariance.latticeGraph 1).Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              (CurvatureVariance.walkCost ω γ : ℝ) < a * γ.length} ≤
                ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  classical
  obtain ⟨a, c, C, ha, hc, hC, h⟩ := measure_longPaths_cost_lt_le F h0
  refine ⟨a, c, C, ha, hc, hC, fun P _ hP V m hm => ?_⟩
  have hP' : IsIIDWeights (P.map Bridge.configEquiv.symm) F := by
    apply (Bridge.isIIDWeights_map_iff _ _).mpr
    rw [MeasurableEquiv.map_map_symm]
    exact hP
  have hsub : {ω : CurvatureVariance.Config 1 | ∃ x ∈ V,
      ∃ y : CurvatureVariance.Vertex 1, ∃ γ : (CurvatureVariance.latticeGraph 1).Walk x y,
        γ.IsPath ∧ m ≤ γ.length ∧ (CurvatureVariance.walkCost ω γ : ℝ) < a * γ.length} ⊆
      Bridge.configEquiv.symm ⁻¹' {ω : Config | ∃ x ∈ V.image Bridge.toVertex.symm,
        ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
          γ.IsPath ∧ m ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * γ.length} := by
    rintro ω ⟨x, hx, y, γ, hγ, hlen, hcost⟩
    obtain ⟨u, rfl⟩ := Bridge.toVertex.surjective x
    obtain ⟨v, rfl⟩ := Bridge.toVertex.surjective y
    let π := (Bridge.walkEquiv u v).symm γ
    have hcosteq : walkCost (Bridge.configEquiv.symm ω) π = CurvatureVariance.walkCost ω γ := by
      have hh := Bridge.walkCost_walkEquiv (Bridge.configEquiv.symm ω) π
      rw [MeasurableEquiv.apply_symm_apply, Equiv.apply_symm_apply] at hh
      exact hh.symm
    have hπ : π.IsPath := by
      rw [← Bridge.isPath_walkEquiv, Equiv.apply_symm_apply]
      exact hγ
    have hπlen : π.length = γ.length := by
      rw [← Bridge.length_walkEquiv, Equiv.apply_symm_apply]
    refine ⟨u, Finset.mem_image.2 ⟨Bridge.toVertex u, hx, Bridge.toVertex.symm_apply_apply u⟩,
      v, π, hπ, hπlen.symm ▸ hlen, ?_⟩
    rw [hcosteq, hπlen]
    exact hcost
  calc P _ ≤ P (Bridge.configEquiv.symm ⁻¹' _) := measure_mono hsub
    _ = (P.map Bridge.configEquiv.symm) _ := (Bridge.configEquiv.symm.map_apply _).symm
    _ ≤ ENNReal.ofReal (C * (V.image Bridge.toVertex.symm).card * Real.exp (-c * m)) :=
      h _ hP' _ m hm
    _ = _ := by rw [Finset.card_image_of_injective _ Bridge.toVertex.symm.injective]

end AhlbergHoffman.Strict.Percolation
