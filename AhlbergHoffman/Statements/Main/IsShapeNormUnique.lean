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
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Providers.IsShapeNormUnique

/-!
# `isShapeNorm_unique`

Frozen statement-surface theorem. Source: AH-tex 443-460 (pins in `sources/SOURCES.md`).
Its proof body may only become `by exact AhlbergHoffman.Providers.IsShapeNormUnique.isShapeNorm_unique`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- At most one norm satisfies the shape theorem. -/
theorem isShapeNorm_unique (P : Measure Config) [IsProbabilityMeasure P] {μ ν : PlaneNorm}
    (hμ : IsShapeNorm P μ) (hν : IsShapeNorm P ν) : μ = ν :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Providers.IsShapeNormUnique.isShapeNorm_unique P hμ hν
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
