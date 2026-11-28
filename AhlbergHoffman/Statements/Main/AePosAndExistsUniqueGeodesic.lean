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
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Providers.AePosAndExistsUniqueGeodesic

/-!
# `ae_pos_and_existsUnique_geodesic`

Frozen statement-surface theorem. Source: AH-tex 251-252 (pins in `sources/SOURCES.md`).
Its proof body may only become `by exact AhlbergHoffman.Providers.AePosAndExistsUniqueGeodesic.ae_pos_and_existsUnique_geodesic`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- Under A1, almost surely all weights are positive and any two points are joined by exactly one
geodesic walk; this is the `Geo(x, y)` of AH ll. 251–252. -/
theorem ae_pos_and_existsUnique_geodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.Providers.AePosAndExistsUniqueGeodesic.ae_pos_and_existsUnique_geodesic P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman
-- FROZEN_ANCHOR_SUFFIX_END
