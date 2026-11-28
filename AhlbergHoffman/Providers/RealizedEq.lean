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
public import AhlbergHoffman.Statements.Realized
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.realized_eq`

The theorem is `AhlbergHoffman.R418.Deductions.realized_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.RealizedEq

open AhlbergHoffman

/-- Almost surely every supporting functional is realized by a ray from the origin. -/
theorem realized_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, realized μ ω = {ρ | IsSupporting μ ρ} :=
  R418.Deductions.realized_eq P hP μ hμ

end AhlbergHoffman.Providers.RealizedEq
