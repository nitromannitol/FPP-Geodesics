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
public import AhlbergHoffman.R418.Deductions

/-!
# Proof of `AhlbergHoffman.midpoint_problem`

The theorem is `AhlbergHoffman.R418.Deductions.midpoint_problem`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.MidpointProblem

open AhlbergHoffman

/-- Theorem 2.1 of Ahlberg and Hoffman under A1. The event "some geodesic walk from `u_k` to `v_k`
visits `0`" contains the event `0 ∈ Geo(u_k, v_k)` of Ahlberg and Hoffman; the two agree on the
almost-sure event where all weights are positive and finite geodesics are unique
(`ae_pos_and_existsUnique_geodesic`). -/
theorem midpoint_problem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (u v : ℕ → ℤ × ℤ) (hu : Tendsto u atTop cofinite) (hv : Tendsto v atTop cofinite) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0) :=
  R418.Deductions.midpoint_problem P hP u v hu hv

end AhlbergHoffman.Providers.MidpointProblem
