-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum

/-!
# `ContractionProperty`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:379-383,422-424; R415 improvement.tex:715-796.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- R415 contraction on the actual road-class infimum.
Directions can be chosen within any prescribed endpoint neighborhood; all scale and
mesh choices precede the universal scale quantifier, and multiplication preserves the progression. -/
def ContractionProperty (P : Measure Config) [IsProbabilityMeasure P] (μ : PlaneNorm) : Prop :=
  ∀ f : FlatFace μ, ∀ η : ℝ, 0 < η → ∃ D : ℕ+, ∃ g : RoadGeometry f,
    ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η ∧
    ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η ∧ (g.s : ℝ) < η ∧
    ∃ q N : ℕ+, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
        (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
          (g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1))) ∧
        (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
          (g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1))) ∧
        roadInfimum P f g (D * n) ≤ (ρ : EReal) * roadInfimum P f g n
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
