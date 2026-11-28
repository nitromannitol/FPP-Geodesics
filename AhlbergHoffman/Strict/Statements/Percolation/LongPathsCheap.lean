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
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import AhlbergHoffman.Strict.Providers.Percolation.LongPathsCheap

/-!
# `measure_longPaths_cheap_le`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:82-85 (Corollary 2.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Uniform in every finite clipping level and in the unclipped configuration. -/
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Percolation.LongPathsCheap.measure_longPaths_cheap_le F hAtom
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
