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
public import AhlbergHoffman.R418.Metric
public import AhlbergHoffman.Bridge.Law
public import AhlbergHoffman.Infra.RayGlue

/-!
# Proof of `AhlbergHoffman.ae_pos_and_existsUnique_geodesic`
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Providers.AePosAndExistsUniqueGeodesic

open AhlbergHoffman

theorem ae_pos_and_existsUnique_geodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p := by
  obtain ⟨F, hFprob, hIID, hF0, -⟩ := hP
  have hlt := Bridge.singleton_lt_bondCriticalProb_of_forall_eq_zero F hF0
  filter_upwards [R418.ae_forall_pos F hF0 P hIID, Bridge.ae_exists_isPath_isGeodesic F hlt P hIID,
    R418.ae_forall_walkCost_ne F hF0 P hIID] with ω hpos hex hne
  refine ⟨hpos, fun u v => ?_⟩
  obtain ⟨γ, hγ, hgγ⟩ := hex u v
  refine ⟨γ, hgγ, fun p hp => ?_⟩
  by_contra hpγ
  have hpp := Glue.isPath_of_isGeodesic hpos hp
  exact hne u v p γ hpp hγ hpγ (hp.trans hgγ.symm)

end AhlbergHoffman.Providers.AePosAndExistsUniqueGeodesic
