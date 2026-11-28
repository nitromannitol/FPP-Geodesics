/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.CompatOrder
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Splice
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.PrefixOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder

/-!
# Disjoint rays and comparison after attachment to a reference

Compatibility makes intersecting selected rays coalesce. A ray attached late to a
reference has the same comparison with two fixed boundaries if it misses both
boundaries and the attachment preserves a sufficiently long reference prefix.
The second assertion is about a simple planar splice; it does not claim that
prepending the reference prefix preserves geodesicity.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Two selected rays that meet have identical suffixes, by compatibility. -/
theorem coalesce_of_compat_meet {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k))
    {x y : ℤ × ℤ} {i j : ℕ} (hmeet : G x i = G y j) :
    Coalesce (G x) (G y) := by
  refine ⟨i, j, fun n => ?_⟩
  rw [← hcompat x i n, hmeet, hcompat y j n]

/-- In a compatible family, distinct tail classes have disjoint vertex sets. -/
theorem disjoint_of_compat_not_coalesce {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hcompat : ∀ x i k, G (G x i) k = G x (i + k))
    {x y : ℤ × ℤ} (hne : ¬ Coalesce (G x) (G y)) :
    Disjoint (range (G x)) (range (G y)) := by
  refine disjoint_left.mpr ?_
  rintro z ⟨i, hi⟩ ⟨j, hj⟩
  exact hne (coalesce_of_compat_meet hcompat (hi.trans hj.symm))

/-- A late attachment preserves a strict comparison when the attached ray
misses both comparison boundaries. Only the resulting splice is asserted simple. -/
theorem endsCCW_of_attach_disjoint {ω : Config} (hω : IsMetricConfig ω)
    {x v : ℤ × ℤ} {E L a g : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (ha : a ∈ rays ω x)
    (hg : g ∈ rays ω v) (ho : EndsCCW E L a)
    (hgE : Disjoint (range g) (range E)) (hga : Disjoint (range g) (range a))
    {k : ℕ} (hcontact : L k = v)
    (havoid : ∀ i ≤ max (splitIndex E L) (splitIndex a L) + 1, L i ∉ range g) :
    EndsCCW E g a := by
  let m := max (splitIndex E L) (splitIndex a L) + 1
  obtain ⟨p, hp, -⟩ := hω.2.2 x v
  obtain ⟨hpk, hpL⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hp hL
    (j := p.length) (m := k) le_rfl
    (by rw [SimpleGraph.Walk.getVert_length, hcontact])
  have hpy : v ∈ range g := ⟨0, hg.1⟩
  have hpavoid : ∀ i ≤ m, p.getVert i ∉ range g := by
    intro i hi
    have hik : i ≤ k := by
      by_contra hn
      exact havoid k (by dsimp only [m] at hi; omega) ⟨0, hg.1.trans hcontact.symm⟩
    rw [hpL i (hpk ▸ hik)]
    exact havoid i hi
  obtain ⟨q, I, J, hmI, hI, hq0, hqp, hpre, htail⟩ :=
    Transfer.exists_planar_ray_of_walk_to_ray p (Glue.isPath_of_isGeodesic hω.1 hp)
      (Glue.isRay_planar hω.1 hg.2) hpy m hpavoid
  have hqc : Coalesce q g := ⟨I, J, htail⟩
  have hqE := Transfer.treeLike_of_geodesic_splice hω hp hE hI hpre htail hgE
  have hqa := Transfer.treeLike_of_geodesic_splice hω hp ha hI hpre htail hga
  have hqL : AgreeUpTo q L m := by
    intro i hi
    rw [hpre i (by omega)]
    exact hpL i (by omega)
  have hEq : E ≠ q := by
    intro he
    obtain ⟨-, hs⟩ := splitIndex_spec (hE.1.trans hL.1.symm) ho.distinct.1
    exact hs ((congrFun he _).trans (hqL _ (by dsimp only [m]; omega)))
  have haq : a ≠ q := by
    intro he
    obtain ⟨-, hs⟩ := splitIndex_spec (ha.1.trans hL.1.symm) ho.distinct.2.1.symm
    exact hs ((congrFun he _).trans (hqL _ (by dsimp only [m]; omega)))
  have hEp := Glue.isRay_planar hω.1 hE.2
  have hLp := Glue.isRay_planar hω.1 hL.2
  have hap := Glue.isRay_planar hω.1 ha.2
  have htree : TreeSBtw E L a := (PartC.endsCCW_iff_treeSBtw hω hE hL ha
    ho.distinct.1 ho.distinct.2.1 ho.left_ne_right).mp ho
  have htq : TreeSBtw E q a := (Transfer.treeSBtw_iff_of_agreeUpTo hEp.adj hap.adj hLp.adj
    (hE.1.trans hL.1.symm) (ha.1.trans hL.1.symm)
    ho.distinct.1 ho.distinct.2.1.symm hqL).mpr htree
  have hqo : EndsCCW E q a := PartC.endsCCW_of_treeSBtw hEp hqp hap
    (hq0.trans hE.1.symm) (ha.1.trans hE.1.symm)
    (PartC.treeLike_symm hqE) hqa (Glue.treeLike_of_mem_rays hω.2.2 hE ha)
    ho.left_ne_right hEq haq.symm htq
  exact ((PartA.endsCCW_congr_coalesce_aux hqc).mp hqo.rotate).rotate.rotate

end AhlbergHoffman.A2.PartB.Ideal
