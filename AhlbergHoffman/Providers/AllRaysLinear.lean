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
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.all_rays_linear`

The theorem is `AhlbergHoffman.R418.Deductions.all_rays_linear`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.AllRaysLinear

open AhlbergHoffman

/-- Theorem 2.5 of Ahlberg and Hoffman under A1. -/
theorem all_rays_linear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
      dir g ⊆ contactArc μ ρ :=
  R418.Deductions.all_rays_linear P hP μ hμ

end AhlbergHoffman.Providers.AllRaysLinear
