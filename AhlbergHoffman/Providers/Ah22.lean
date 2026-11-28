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
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.ah_2_2`

The theorem is `AhlbergHoffman.R418.Deductions.ah_2_2`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.Ah22

open AhlbergHoffman

/-- Theorem 2.2 of Ahlberg and Hoffman. -/
theorem ah_2_2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (hdiff : DifferentiableAt ℝ μ.1 u) :
    P {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
    P {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0 :=
  R418.Deductions.ah_2_2 P hP μ hμ u hu hdiff

end AhlbergHoffman.Providers.Ah22
