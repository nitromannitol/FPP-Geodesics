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
public import AhlbergHoffman.Providers.AtomLtHalf.ExistsIsShapeNorm

/-!
# `exists_isShapeNorm_of_atom_lt_half`

Source: `papers/simplified/Combined/paper.pdf`, Part I, Section 1 (the standing hypotheses of the
statement "Differentiability" and the shape theorem for them). The hypotheses are exactly those of
`differentiableAt_shapeNorm_of_atom_lt_half` and `shapeNorm_sphere_regularC1Curve_of_atom_lt_half`, so
with this theorem those two hold for the limit-shape norm with no further hypothesis; under A1 the
statement is `exists_isShapeNorm`, and `isShapeNorm_unique` gives that the norm is unique.
The statement is fixed; its proof applies `AhlbergHoffman.Providers.AtomLtHalf.exists_isShapeNorm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- The shape theorem for i.i.d. weights whose law gives mass less than `1/2` to its essential infimum
(atoms elsewhere are allowed), when the minimum of the four weights at the origin has a finite second
moment: the limit-shape norm exists. -/
theorem exists_isShapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Providers.AtomLtHalf.exists_isShapeNorm P F hPF hAtom hMoment
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
