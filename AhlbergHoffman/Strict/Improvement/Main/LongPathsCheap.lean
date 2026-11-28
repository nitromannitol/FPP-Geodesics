/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Obligations.CheapLongPaths

/-!
# Provider of `measure_longPaths_cheap_le`

Source Part V, Section 2; the lemma `cheapLongPaths` has exactly the frozen type.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.Main

/-- Long simple paths of small clipped cost are exponentially unlikely (Part V, Section 2). -/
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
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) :=
  cheapLongPaths F hAtom

end AhlbergHoffman.Strict.Improvement.Main
