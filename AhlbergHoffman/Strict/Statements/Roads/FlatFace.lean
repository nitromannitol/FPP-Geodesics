-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.Convex.Segment

/-!
# `FlatFace`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:44,422-426 (maximal supporting face).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- A nontrivial maximal contact segment of the closed norm unit ball. -/
structure FlatFace (μ : PlaneNorm) where
  h : Plane →L[ℝ] ℝ
  a : Plane
  b : Plane
  a_ne_b : a ≠ b
  norm_a : μ.1 a = 1
  norm_b : μ.1 b = 1
  dominated : ∀ x, h x ≤ μ.1 x
  contact_eq : {x : Plane | μ.1 x ≤ 1 ∧ h x = 1} = segment ℝ a b

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
