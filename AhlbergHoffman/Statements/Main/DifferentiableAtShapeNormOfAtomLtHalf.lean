-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Statements.VEdge
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import AhlbergHoffman.Ordinary.Main.DifferentiableAtShapeNormOfAtomLtHalf

/-!
# `differentiableAt_shapeNorm_of_atom_lt_half`

Source: `papers/simplified/Combined/paper.pdf`, Part I, Section 1 (statement "Differentiability"),
with the standing hypotheses of that section; the proof is in Part I, Sections 2–6.
`differentiableAt_shapeNorm` is its atomless case. The paper's further clause "∂B is a regular C¹ curve" is not
part of this statement; it is the separate theorem `shapeNorm_sphere_regularC1Curve_of_atom_lt_half`.
The statement is fixed; its proof applies
`AhlbergHoffman.Ordinary.Main.differentiableAt_shapeNorm_of_atom_lt_half`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- Differentiability of the shape norm for i.i.d. weights whose law gives mass less than `1/2` to its essential
infimum (atoms elsewhere are allowed), when the minimum of the four weights at the origin has a finite second
moment: the shape norm is differentiable away from `0`. -/
theorem differentiableAt_shapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Ordinary.Main.differentiableAt_shapeNorm_of_atom_lt_half P F hPF hAtom hMoment μ hμ x hx
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
