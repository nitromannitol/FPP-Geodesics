/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Tails
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.PrefixOrder
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Splice
public import AhlbergHoffman.A2.PartB.TransferAux.Limits
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder

/-!
# Prefix limits remain in a closed interval of ends

Splice a finite target geodesic to a late tail of the target ray. Its first
visit to that tail preserves any fixed limit prefix. The tail misses both
boundary rays, so the spliced ray and the boundaries form a rooted plane
tree. Its strict circular order is the target order and is determined by
a sufficiently long prefix whenever the limit differs from both boundaries.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

theorem prefixLimit_in_endInterval {ω : Config} (hω : IsMetricConfig ω)
    {x v : ℤ × ℤ} {L H E r k : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hH : H ∈ rays ω x)
    (hext : EndsCCW H E L) (hr : r ∈ rays ω v)
    (hrbetween : EndsCCW L r H) (hk : IsGeodesicPrefixLimit ω x r k) :
    Coalesce k L ∨ Coalesce k H ∨ EndsCCW L k H := by
  have hkray := mem_rays_of_prefixLimit hk
  have hLp := Glue.isRay_planar hω.1 hL.2
  have hHp := Glue.isRay_planar hω.1 hH.2
  have hrp := Glue.isRay_planar hω.1 hr.2
  have hkp := Glue.isRay_planar hω.1 hkray.2
  by_cases hLk : L = k
  · exact Or.inl ⟨0, 0, fun n => congrFun hLk.symm (0 + n)⟩
  by_cases hHk : H = k
  · exact Or.inr (Or.inl ⟨0, 0, fun n => congrFun hHk.symm (0 + n)⟩)
  by_cases hkr : Coalesce k r
  · exact Or.inr (Or.inr
      (((PartA.endsCCW_congr_coalesce_aux hkr).2 hrbetween.rotate).rotate.rotate))
  have hnrL : ¬ Coalesce r L := PartA.not_coalesce_of_endsCCW hrp hLp hrbetween.rotate
  have hnrH : ¬ Coalesce r H := fun hc =>
    PartA.not_coalesce_of_endsCCW hHp hrp hrbetween.rotate.rotate (PartA.coalesce_symmetric hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_notMem_range_of_not_coalesce hω hL hr hnrL).and
      (eventually_notMem_range_of_not_coalesce hω hH hr hnrH))
  let b : ℕ → ℤ × ℤ := fun n => r (N + n)
  have hbp : Planar.IsRay squareLattice b := PartC.isRay_shift hrp N
  have hbL : Disjoint (range b) (range L) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨n, rfl⟩ hz
    exact (hN (N + n) (by omega)).1 hz
  have hbH : Disjoint (range b) (range H) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨n, rfl⟩ hz
    exact (hN (N + n) (by omega)).2 hz
  let m := max (splitIndex L k) (splitIndex H k) + 1
  obtain ⟨j, ⟨p, hp, -, hagree⟩, hj⟩ :=
    ((hk m).and_eventually (eventually_ge_atTop N)).exists
  have hy : r j ∈ range b := by
    refine ⟨j - N, ?_⟩
    dsimp only [b]
    rw [Nat.add_sub_of_le hj]
  have havoid : ∀ i ≤ m, p.getVert i ∉ range b := by
    rintro i hi ⟨n, hn⟩
    have hmeet : k i = r (N + n) := (hagree i hi).symm.trans hn.symm
    exact hkr (coalesce_of_prefixLimit_meets hω hr hk hmeet)
  obtain ⟨q, I, J, hmI, hI, hq0, hqp, hpre, htail⟩ :=
    exists_planar_ray_of_walk_to_ray p (Glue.isPath_of_isGeodesic hω.1 hp) hbp hy m havoid
  have hcqr : Coalesce q r := by
    refine ⟨I, N + J, fun n => ?_⟩
    rw [htail]
    change r (N + (J + n)) = r (N + J + n)
    rw [Nat.add_assoc]
  have hqL : q ≠ L := by
    intro he
    exact hnrL (PartA.coalesce_symmetric (he ▸ hcqr))
  have hqH : q ≠ H := by
    intro he
    exact hnrH (PartA.coalesce_symmetric (he ▸ hcqr))
  have hqLt := treeLike_of_geodesic_splice hω hp hL hI hpre htail hbL
  have hqHt := treeLike_of_geodesic_splice hω hp hH hI hpre htail hbH
  have hoq : EndsCCW L q H :=
    ((PartA.endsCCW_congr_coalesce_aux hcqr).2 hrbetween.rotate).rotate.rotate
  have htq : TreeSBtw L q H := PartA.treeSBtw_of_endsCCW hLp hqp hHp
    (hq0.trans hL.1.symm) (hH.1.trans hL.1.symm)
    (PartC.treeLike_symm hqLt) hqHt (Glue.treeLike_of_mem_rays hω.2.2 hL hH)
    hext.left_ne_right.symm hqL.symm hqH hoq
  have hqk : AgreeUpTo q k m := fun i hi => (hpre i (by omega)).trans (hagree i hi)
  have htk : TreeSBtw L k H := (treeSBtw_iff_of_agreeUpTo hLp.adj hHp.adj hkp.adj
    (hL.1.trans hkray.1.symm) (hH.1.trans hkray.1.symm) hLk hHk hqk).1 htq
  exact Or.inr (Or.inr ((PartC.endsCCW_iff_treeSBtw hω hL hkray hH hLk (Ne.symm hHk)
    hext.left_ne_right.symm).2 htk))

end AhlbergHoffman.A2.PartB.Transfer
