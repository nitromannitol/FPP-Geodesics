-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumPos

/-!
# `le_roadInfimum`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:304-319 (Proposition 6.4, uniformity).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- The positive lower bound is uniform in nearby directions and small `s`.
The scale threshold may depend on the geometry. -/
theorem le_roadInfimum
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1))) →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1))) →
          (c : EReal) ≤ roadInfimum P f g n :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumPos.le_roadInfimum P F hPF p hp hMoment hAtom μ hμ f
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
