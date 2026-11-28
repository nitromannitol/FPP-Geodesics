/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Paths.HighEdges

/-! # Uniform lower tails for costs at every clipping level -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Percolation

/-- Every above-level edge contributes at least the level to the clipped path cost. -/
theorem high_count_mul_le_clipped_cost (ω : Config) (b : ℝ≥0) (M : ℝ≥0∞)
    (hM : (b : ℝ≥0∞) ≤ M) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    (b : ℝ) * (γ.darts.filter fun d => b < ω ⟨d.edge, d.edge_mem⟩).length ≤
      (γ.darts.map fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal).sum := by
  have hcost (d : grid.Dart) (hd : b < ω ⟨d.edge, d.edge_mem⟩) :
      (b : ℝ) ≤ (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal := by
    have hfin : min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M ≠ ⊤ :=
      ne_of_lt ((min_le_left _ _).trans_lt ENNReal.coe_lt_top)
    have hle : (b : ℝ≥0∞) ≤ min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M :=
      le_min (by exact_mod_cast hd.le) hM
    exact ENNReal.toReal_mono hfin hle
  induction γ.darts with
  | nil => simp
  | cons d l ih =>
    by_cases hd : b < ω ⟨d.edge, d.edge_mem⟩
    · simp [hd, mul_add]
      linarith only [ih, hcost d hd]
    · simp [hd]
      exact ih.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- The high-edge bound controls the lower cost tail, uniformly in finite or infinite clipping. -/
theorem measure_longPaths_cheap_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∃ M₀ : ℝ≥0, 1 ≤ M₀ ∧
      ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m →
          ∀ M : ℝ≥0∞, (M₀ : ℝ≥0∞) ≤ M →
            P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              (γ.darts.map fun d =>
                (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal).sum
                  ≤ ε * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  obtain ⟨b, hb, _, θ, c, C, hθ, hc, hC, hbound⟩ := measure_longPaths_fewHigh_le F hAtom
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (lt_of_le_of_lt (show 0 ≤ weightEssInf F from bot_le) hb)
  let ε : ℝ := (b : ℝ) * θ / 2
  refine ⟨ε, c, C, by dsimp [ε]; positivity, hc, hC, max 1 b, le_max_left _ _,
    fun P _ hP V m hm M hM => ?_⟩
  refine (measure_mono ?_).trans (hbound P hP V m hm)
  rintro ω ⟨x, hx, y, γ, hγ, hlen, hcheap⟩
  refine ⟨x, hx, y, γ, hγ, hlen, ?_⟩
  have hbM : (b : ℝ≥0∞) ≤ M :=
    (show (b : ℝ≥0∞) ≤ (max 1 b : ℝ≥0) by exact_mod_cast le_max_right 1 b).trans hM
  have hcount := high_count_mul_le_clipped_cost ω b M hbM γ
  have hlen0 : (0 : ℝ) < γ.length := by exact_mod_cast (show 0 < γ.length by omega)
  have hpos : 0 < (b : ℝ) * θ * γ.length := mul_pos (mul_pos hb0 hθ) hlen0
  apply (mul_lt_mul_iff_right₀ hb0).mp
  calc (b : ℝ) * _ ≤ _ := hcount
    _ ≤ ε * γ.length := hcheap
    _ < (b : ℝ) * (θ * γ.length) := by
      dsimp [ε]
      nlinarith only [hpos]

end AhlbergHoffman.Strict.Percolation
