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
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.no_disjoint_rays_no_bigeodesic`

The theorem is `AhlbergHoffman.R418.Deductions.no_disjoint_rays_no_bigeodesic`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.NoDisjointRaysNoBigeodesic

open AhlbergHoffman

/-- Theorem 2.2 of Ahlberg and Hoffman under A1, for every fixed direction, with no
differentiability hypothesis. -/
theorem no_disjoint_rays_no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) :=
  R418.Deductions.no_disjoint_rays_no_bigeodesic P hP u hu

end AhlbergHoffman.Providers.NoDisjointRaysNoBigeodesic
