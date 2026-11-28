/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Order
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Topology
public import AhlbergHoffman.Infra.RayGlue

/-!
# The non-coalescence bound: the sides of the line of two rays

* `Route.F465`: on the metric event two distinct rays from a common root
  are tree-like planar rays, so `Planar.lineOfRays a b` is a line, and the side of a remote tail `k` is decided by
  the order of the ends (`endsCCW_iff_eventually_isRightOf_lineOfRays`); the left-hand equivalence is the
  right-hand one for `(b, a)`, because `lineOfRays b a` is `lineOfRays a b` traversed backwards.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The sides of a line of two rays**: the line `Υ` of two rays and the sides of a remote tail. -/
theorem Route.F465 : Stmt.F465 := by
  intro P _ hP
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  intro v x a b k ha hb hab hk hka hkb
  have hline : Planar.IsLine Planar.squareLattice (Planar.lineOfRays a b) :=
    Planar.isLine_lineOfRays (Glue.isRay_planar hω.1 ha.2) (Glue.isRay_planar hω.1 hb.2)
      (ha.1.trans hb.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 ha hb) hab
  refine ⟨hline, PartB.Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays hω ha hb hab hk hka hkb, ?_⟩
  have h0 : a 0 = b 0 := ha.1.trans hb.1.symm
  have hswap : Planar.lineOfRays b a = fun n => Planar.lineOfRays a b (-n) :=
    funext (PartC.OuterConeArcs.lineOfRays_swap h0 hab)
  have key := PartB.Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays hω hb ha hab.symm hk hkb hka
  rw [hswap] at key
  simp only [Planar.isRightOf_neg_iff] at key
  rw [← key]
  exact ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩

end AhlbergHoffman.A2.PartF
