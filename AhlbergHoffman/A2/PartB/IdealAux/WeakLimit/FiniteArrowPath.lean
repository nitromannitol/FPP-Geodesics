/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteArrow

/-!
# Finite-target arrows follow the unique geodesic

On the metric event, a tight finite-target step is the first step of the unique geodesic to that
target. This identifies the finite arrow path with finite geodesic prefixes before passing to a
prefix limit.
-/

@[expose] public section

open AhlbergHoffman
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A tight step at the root is the first edge of the unique finite geodesic to the target. -/
theorem finiteTargetStep_eq_uniqueGeodesic_firstStep {ω : Config} (hω : IsMetricConfig ω)
    {x y : WeakVertex} {k : Fin 4} (hk : finiteTargetTight ω x y k)
    (p : grid.Walk x y) (hp : IsGeodesic ω p) :
    p.getVert 1 = x + unitVec k := by
  let v := x + unitVec k
  have hadj : grid.Adj x v := by
    dsimp [v]
    exact R418.Exist.grid_adj_add_unitVec x k
  have he : (⟨s(x, v), hadj⟩ : Edge) = R418.Exist.nbrEdge x k := by
    apply Subtype.ext
    rfl
  obtain ⟨q, hq, hqunique⟩ := hω.2.2 v y
  let r : grid.Walk x y := SimpleGraph.Walk.cons hadj q
  have hr : IsGeodesic ω r := by
    change walkCost ω r = passageTime ω x y
    dsimp [r]
    rw [Shape.walkCost_cons, hq, he]
    simpa [finiteTargetTight, v] using hk.symm
  have huniq := hω.2.2 x y
  obtain ⟨p₀, hp₀, hp₀unique⟩ := huniq
  have hrp : r = p₀ := hp₀unique r hr
  have hpp₀ : p = p₀ := hp₀unique p hp
  rw [hpp₀, ← hrp]
  change (SimpleGraph.Walk.cons hadj q).getVert 1 = v
  rw [SimpleGraph.Walk.getVert_cons_succ]
  simp

end AhlbergHoffman.A2.PartB.Ideal
