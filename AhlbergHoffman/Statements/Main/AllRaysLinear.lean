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
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Providers.AllRaysLinear

/-!
# `all_rays_linear`

Frozen statement-surface theorem. Source: R418 main (4); AH-tex 336-338 (pins in `sources/SOURCES.md`).
Its proof body may only become `by exact AhlbergHoffman.Providers.AllRaysLinear.all_rays_linear`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- R418 (4) = AH Theorem 2.5 (PDF numbering). -/
theorem all_rays_linear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
      dir g ⊆ contactArc μ ρ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Providers.AllRaysLinear.all_rays_linear P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
