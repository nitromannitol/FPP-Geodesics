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
public import AhlbergHoffman.R413.Lowering.Lemma6Limit
public import AhlbergHoffman.R413.Grid.Lemma8

/-!
# Proof of `AhlbergHoffman.differentiableAt_shapeNorm`

`R413.lemma5Statement` and `R413.lemma8Statement` discharge the two hypotheses of
`R413.differentiableAt_of_lemma5_lemma8`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.DifferentiableAtShapeNorm

open AhlbergHoffman

/-- Under A1, the norm of the limit shape is differentiable away from `0`. -/
theorem differentiableAt_shapeNorm (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x :=
  R413.differentiableAt_of_lemma5_lemma8 R413.lemma5Statement R413.lemma8Statement P hP μ hμ x hx

end AhlbergHoffman.Providers.DifferentiableAtShapeNorm
