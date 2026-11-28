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
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.Realized
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.ah_2_6`

The theorem is `AhlbergHoffman.R418.Deductions.ah_2_6`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.Ah26

open AhlbergHoffman

/-- Theorem 2.6 of Ahlberg and Hoffman. -/
theorem ah_2_6 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), C ⊆ {ρ | IsSupporting μ ρ} ∧ IsClosed C ∧
      {ρ | IsTangent μ ρ} ⊆ C ∧ (∀ᵐ ω ∂P, realized μ ω = C) ∧
      ∀ ρ ∈ C, P {ω | ∃ g ∈ rays ω 0, ∃ h ∈ rays ω 0, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ} = 0 :=
  R418.Deductions.ah_2_6 P hP μ hμ

end AhlbergHoffman.Providers.Ah26
