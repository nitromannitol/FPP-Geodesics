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
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PlaneNorm

/-!
# The shape-theorem norm.

Frozen statement-surface definition. Source: AH-tex 443-460 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- `μ` is the norm of the limit shape: almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`. -/
def IsShapeNorm (P : Measure Config) (μ : PlaneNorm) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
    cofinite (𝓝 0)

end AhlbergHoffman
