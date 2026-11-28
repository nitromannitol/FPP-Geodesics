/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.BasicLine
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketOrder
public import AhlbergHoffman.A2.PartA.EndOrderAux

/-!
# Pocket sides and end order

Finite intersections of noncoalescing geodesics
allow the planar end-order criterion to be applied to the pocket line.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace OneCornerPocketAux

theorem eventually_off_two_rays {ω : Config} (hω : IsMetricConfig ω)
    {c gp gm : Ray} (hc : c ∈ rays ω (c 0))
    (hp : gp ∈ rays ω (gp 0)) (hm : gm ∈ rays ω (gm 0))
    (hnp : ¬ Coalesce c gp) (hnm : ¬ Coalesce c gm) :
    ∀ᶠ k : ℕ in atTop, c k ∉ Set.range gp ∪ Set.range gm := by
  have hf := (PartA.finite_range_inter_of_not_coalesce hω hc hp hnp).union
    (PartA.finite_range_inter_of_not_coalesce hω hc hm hnm)
  have hi := (Glue.isRay_planar hω.1 hc.2).injective
  have hfin : {k : ℕ | c k ∈ Set.range gp ∪ Set.range gm}.Finite := by
    apply (hf.preimage hi.injOn).subset
    intro k hk
    exact hk.elim (fun h => Or.inl ⟨⟨k, rfl⟩, h⟩) (fun h => Or.inr ⟨⟨k, rfl⟩, h⟩)
  have he : ∀ᶠ k : ℕ in cofinite, c k ∉ Set.range gp ∪ Set.range gm :=
    hfin.compl_mem_cofinite
  rwa [Nat.cofinite_eq_atTop] at he

end OneCornerPocketAux

theorem Route.F125 (hF122 : Stmt.F122) : Stmt.F125 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF122 P hP hC hr₁ hr₂, ae_isMetricConfig P hP,
    (hC r₁ hr₁).1.1.2.1, (hC r₂ hr₂).1.1.2.1] with ω hl hmet hg₁ hg₂
  intro ξ hω hξ n c hc hnp hnm
  subst ω
  have hp : rightRay C r₁ r₂ ξ n ∈ rays ξ.ω (rightRay C r₁ r₂ ξ n 0) := by
    change C.G r₁ ξ.ω _ ∈ rays ξ.ω (C.G r₁ ξ.ω _ 0)
    rw [(hg₁ _).1]
    exact hg₁ _
  have hm : leftRay C r₁ r₂ ξ n ∈ rays ξ.ω (leftRay C r₁ r₂ ξ n 0) := by
    change C.G r₂ ξ.ω _ ∈ rays ξ.ω (C.G r₂ ξ.ω _ 0)
    rw [(hg₂ _).1]
    exact hg₂ _
  have hadj : Planar.squareLattice.Adj (rightRay C r₁ r₂ ξ n 0) (leftRay C r₁ r₂ ξ n 0) := by
    change Planar.squareLattice.Adj (C.G r₁ ξ.ω _ 0) (C.G r₂ ξ.ω _ 0)
    rw [(hg₁ _).1, (hg₂ _).1]
    exact (Separation.adj_corner _ _).symm
  have hd := ((hl ξ rfl hξ).1 n n).symm
  have key := PartE.endsCCW_iff_eventually_pocketLineOfRays
    (Glue.isRay_planar hmet.1 hp.2) (Glue.isRay_planar hmet.1 hm.2) hadj hd
    (Glue.isRay_planar hmet.1 hc.2)
    (OneCornerPocketAux.eventually_off_two_rays hmet hc hp hm hnp hnm)
  constructor
  · change (∀ᶠ k : ℕ in atTop, Planar.IsLeftOf (pocketLine C r₁ r₂ ξ n) (c k)) ↔ _
    rw [OneCornerPocketAux.pocketLine_eq_shifted_line ξ n hd]
    exact (eventually_congr (Eventually.of_forall fun k =>
      PartE.isLeftOf_comp_add_iff _ 1 (c k))).trans key.1.symm
  · change (∀ᶠ k : ℕ in atTop, Planar.IsRightOf (pocketLine C r₁ r₂ ξ n) (c k)) ↔ _
    rw [OneCornerPocketAux.pocketLine_eq_shifted_line ξ n hd]
    exact (eventually_congr (Eventually.of_forall fun k =>
      PartE.isRightOf_comp_add_iff _ 1 (c k))).trans key.2.symm

end AhlbergHoffman.A2.PartF
