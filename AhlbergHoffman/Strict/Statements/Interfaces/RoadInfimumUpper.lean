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
public import AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumUpper

/-!
# `roadInfimum_nonneg_le`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:272-276,294-302 (Lemma 6.2, Proposition 6.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- Initialization, with finite nonempty competitors on a fixed arithmetic progression. -/
theorem roadInfimum_nonneg_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
    ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      0 ≤ roadInfimum P f g n ∧
      roadInfimum P f g n ≤
        ((C * (n : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2) : ℝ) : EReal) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumUpper.roadInfimum_nonneg_le P F hPF p hp hp₂ hMoment hAtom μ hμ f
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
