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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
public import AhlbergHoffman.Ordinary.Main.ShapeNormSphereC1OfAtomLtHalf

/-!
# `shapeNorm_sphere_regularC1Curve_of_atom_lt_half`

Companion to `differentiableAt_shapeNorm_of_atom_lt_half`.
Source: `papers/simplified/Combined/paper.pdf`, Part I, Section 1 (statement "Differentiability": "∂B is a
regular C¹ curve"), with the standing hypotheses of that section; the proof is in Part I, Section 6 (the radial
parametrization `e(θ)/μ(e(θ))` has determinant with its derivative equal to `1/μ(e(θ))²`, hence is a regular C¹
parametrization). Here the unit sphere `∂B = {x | μ x = 1}` of the shape norm is the range of a `C¹`,
`2π`-periodic map `γ : ℝ → ℝ²` with nowhere vanishing derivative that is injective on one period `[0, 2π)`.
The statement is fixed; its proof applies
`AhlbergHoffman.Ordinary.Main.shapeNorm_sphere_regularC1Curve_of_atom_lt_half`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- Regularity of the unit sphere of the shape norm for i.i.d. weights whose law gives mass less than `1/2` to its
essential infimum (atoms elsewhere are allowed), when the minimum of the four weights at the origin has a finite
second moment: the unit sphere `{x | μ x = 1}` is a regular `C¹` closed curve, that is, the range of a `C¹`
`2π`-periodic parametrization with nowhere vanishing derivative, injective on one period. -/
theorem shapeNorm_sphere_regularC1Curve_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      Set.range γ = {x : Plane | μ.1 x = 1} :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Ordinary.Main.shapeNorm_sphere_regularC1Curve_of_atom_lt_half P F hPF hAtom hMoment μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
