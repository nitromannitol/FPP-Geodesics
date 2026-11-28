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
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Providers.UniqueAtSupport

/-!
# `unique_at_support`

Frozen statement-surface theorem. Source: R418 main (5), second part; AH-tex 346-352 (pins in `sources/SOURCES.md`).
Its proof body may only become `by exact AhlbergHoffman.Providers.UniqueAtSupport.unique_at_support`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- R418 (5), second part: uniqueness at each fixed supporting functional. -/
theorem unique_at_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Providers.UniqueAtSupport.unique_at_support P hP μ hμ ρ hρ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
