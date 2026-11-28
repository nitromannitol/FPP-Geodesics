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
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.card_rays`

The theorem is `AhlbergHoffman.R418.Deductions.card_rays`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.CardRays

open AhlbergHoffman

/-- Almost surely every vertex has continuum many rays. -/
theorem card_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum :=
  R418.Deductions.card_rays P hP

end AhlbergHoffman.Providers.CardRays
