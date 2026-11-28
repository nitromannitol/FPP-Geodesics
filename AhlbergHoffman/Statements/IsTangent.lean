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
public import AhlbergHoffman.Statements.PlaneNorm

/-!
# Tangent functionals.

Frozen statement-surface definition. Source: AH-tex 332-334 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- `ρ` is tangent to `B`: `{ρ = 1}` is the unique supporting line of `B` at some point of `∂B`. -/
def IsTangent (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ p : Plane, μ.1 p = 1 ∧ ρ p = 1 ∧ (∀ q : Plane, μ.1 q ≤ 1 → ρ q ≤ 1) ∧
    ∀ σ : Plane →L[ℝ] ℝ, (σ p = 1 ∧ ∀ q : Plane, μ.1 q ≤ 1 → σ q ≤ 1) → σ = ρ

end AhlbergHoffman
