/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Separation
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Order

/-!
# Exclusion of intermediate ends using lattice sides

A reference ray and a connector avoiding both boundary tails put the new
root on the exterior lattice side. A prefix limit avoiding those tails
cannot have an end strictly between them. No identification of plane wedge
components with lattice sides is used.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

theorem toPlane_mem_wedgeCurve_of_mem_lineOfRays {ω : Config}
    (hω : IsMetricConfig ω) {v : ℤ × ℤ} {a h : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hh : h ∈ rays ω v) (hne : a ≠ h)
    {z : ℤ × ℤ} (hz : z ∈ range (lineOfRays a h)) :
    toPlane z ∈ wedgeCurve a h hω ha hh hne := by
  have hsplit := splitIndex_spec (ha.1.trans hh.1.symm) hne
  have hoff (j : ℕ) (hj : splitIndex a h ≤ j) : ¬ AgreeUpTo a h (j + 1) := by
    intro heq
    exact hsplit.2 (heq (splitIndex a h + 1) (by omega))
  rcases mem_range_lineOfRays hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (toPlane_mem_wedgeCurve_iff hω ha hh hne).2 ⟨j, hoff j hj, Or.inl rfl⟩
  · exact (toPlane_mem_wedgeCurve_iff hω ha hh hne).2 ⟨j, hoff j hj, Or.inr rfl⟩

/-- A connector and the entire third ray stay on the reference side of the
boundary line, excluding a strict intermediate end. -/
theorem not_endsCCW_of_avoiding_connector {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a h E k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hh : h ∈ rays ω v) (hE : E ∈ rays ω v)
    (hext : EndsCCW h E a) (hk : k ∈ rays ω x)
    (hEoff : ∀ j, E j ∉ range (lineOfRays a h))
    (p : grid.Walk v x) (hpoff : ∀ z ∈ p.support, z ∉ range (lineOfRays a h))
    (hkoff : ∀ j, k j ∉ range (lineOfRays a h)) : ¬ EndsCCW a k h := by
  have hadjE : ∀ j, squareLattice.Adj (E j) (E (j + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hE.2.1
  have hadjk : ∀ j, squareLattice.Adj (k j) (k (j + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hk.2.1
  have hEp := Glue.isRay_planar hω.1 hE.2
  have hap := Glue.isRay_planar hω.1 ha.2
  have hhp := Glue.isRay_planar hω.1 hh.2
  have hv : ¬ IsRightOf (lineOfRays a h) v := by
    intro hv
    have hall : ∀ᶠ j in atTop, IsRightOf (lineOfRays a h) (E j) :=
      Eventually.of_forall fun j =>
        (isRightOf_iff_of_seq hadjE (Nat.zero_le j) (fun l _ _ => hEoff l)).1
          (by simpa only [hE.1] using hv)
    have hncEa : ¬ Coalesce E a := fun hc =>
      PartA.not_coalesce_of_endsCCW hap hEp hext.rotate.rotate (PartA.coalesce_symmetric hc)
    have hncEh : ¬ Coalesce E h := PartA.not_coalesce_of_endsCCW hEp hhp hext.rotate
    exact hext.not_swap
      ((endsCCW_iff_eventually_isRightOf_lineOfRays hω ha hh
        hext.left_ne_right.symm hE hncEa hncEh).2 hall).rotate.rotate
  have hx : ¬ IsRightOf (lineOfRays a h) x := by
    let p' : squareLattice.Walk v x := p.mapLe (le_of_eq Glue.grid_eq_squareLattice)
    have hp' : ∀ z ∈ p'.support, z ∉ range (lineOfRays a h) := by
      simpa only [p', SimpleGraph.Walk.support_mapLe_eq_support] using hpoff
    exact fun hx => hv ((isRightOf_iff_of_walk p' hp').2 hx)
  intro hord
  have hkp := Glue.isRay_planar hω.1 hk.2
  have hnca : ¬ Coalesce k a := PartA.not_coalesce_of_endsCCW hkp hap hord.rotate
  have hnch : ¬ Coalesce k h := fun hc =>
    PartA.not_coalesce_of_endsCCW hhp hkp hord.rotate.rotate (PartA.coalesce_symmetric hc)
  obtain ⟨j, hj⟩ :=
    ((endsCCW_iff_eventually_isRightOf_lineOfRays hω ha hh hext.left_ne_right.symm
      hk hnca hnch).1 hord).exists
  exact hx (by
    have := (isRightOf_iff_of_seq hadjk (Nat.zero_le j) (fun l _ _ => hkoff l)).2 hj
    simpa only [hk.1] using this)

/-- A noncoalescing prefix limit to `a` cannot lie strictly between `a`
and `h` when a ray from the new root visits their common stem and then
coalesces with `h`. -/
theorem prefixLimit_not_between_of_avoiding_connector {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a h E q k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hh : h ∈ rays ω v) (hE : E ∈ rays ω v)
    (hext : EndsCCW h E a) (hq : q ∈ rays ω x) (hcoal : Coalesce q h)
    {i l : ℕ} (hah : AgreeUpTo a h i) (hqmeet : q l = h i)
    (hEm : ¬ AgreeUpTo E a i)
    (p : grid.Walk v x) (hpoff : ∀ z ∈ p.support,
      toPlane z ∉ wedgeCurve a h hω ha hh hext.left_ne_right.symm)
    (hk : IsGeodesicPrefixLimit ω x a k) (hnc : ¬ Coalesce k a) :
    ¬ EndsCCW a k h := by
  have hkr := mem_rays_of_prefixLimit hk
  have htail := equal_tails_of_coalesce_of_meet hω hq hh hcoal hqmeet
  have hkcurve : ∀ j, toPlane (k j) ∉ wedgeCurve a h hω ha hh hext.left_ne_right.symm := by
    intro j hcurve
    obtain ⟨n, hn, han | hhn⟩ :=
      (toPlane_mem_wedgeCurve_iff hω ha hh hext.left_ne_right.symm).1 hcurve
    · exact hnc (coalesce_of_prefixLimit_meets hω ha hk han.symm)
    · have hin := PartC.le_curve_index_of_agree hah hn
      have hqeq : q (l + (n - i)) = h n := by
        rw [htail, Nat.add_sub_of_le hin]
      obtain ⟨hindex, hprefix⟩ := Glue.treeLike_of_mem_rays hω.2.2 hkr hq j
        (l + (n - i)) (hhn.symm.trans hqeq.symm)
      have hmeet : k l = a i :=
        (hprefix l (by omega)).trans (hqmeet.trans (hah i le_rfl).symm)
      exact hnc (coalesce_of_prefixLimit_meets hω ha hk hmeet)
  refine not_endsCCW_of_avoiding_connector hω ha hh hE hext hkr ?_ p ?_ ?_
  · intro j hj
    exact PartC.toPlane_notMem_wedgeCurve_of_not_agree hω ha hh hE hext hah hEm j
      (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω ha hh hext.left_ne_right.symm hj)
  · intro z hz hline
    exact hpoff z hz (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω ha hh hext.left_ne_right.symm hline)
  · intro j hj
    exact hkcurve j (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω ha hh hext.left_ne_right.symm hj)

/-- Swapping the boundary rays preserves the lattice vertices of their
unoriented separating curve. -/
theorem toPlane_mem_wedgeCurve_swap_iff {ω : Config} (hω : IsMetricConfig ω)
    {v z : ℤ × ℤ} {a h : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v) (hh : h ∈ rays ω v)
    (hne : a ≠ h) :
    toPlane z ∈ wedgeCurve a h hω ha hh hne ↔
      toPlane z ∈ wedgeCurve h a hω hh ha hne.symm := by
  rw [toPlane_mem_wedgeCurve_iff hω ha hh hne,
    toPlane_mem_wedgeCurve_iff hω hh ha hne.symm]
  constructor <;> rintro ⟨j, hj, hz⟩
  · exact ⟨j, fun hagree => hj (fun i hi => (hagree i hi).symm), hz.symm⟩
  · exact ⟨j, fun hagree => hj (fun i hi => (hagree i hi).symm), hz.symm⟩

/-- The same exclusion for the other orientation of the boundary curve. -/
theorem prefixLimit_not_between_reverse_of_avoiding_connector {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a h E q k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hh : h ∈ rays ω v) (hE : E ∈ rays ω v)
    (hext : EndsCCW a E h) (hq : q ∈ rays ω x) (hcoal : Coalesce q h)
    {i l : ℕ} (hah : AgreeUpTo a h i) (hqmeet : q l = h i)
    (hEm : ¬ AgreeUpTo E h i)
    (p : grid.Walk v x) (hpoff : ∀ z ∈ p.support,
      toPlane z ∉ wedgeCurve a h hω ha hh hext.left_ne_right)
    (hk : IsGeodesicPrefixLimit ω x a k) (hnc : ¬ Coalesce k a) :
    ¬ EndsCCW h k a := by
  have hkr := mem_rays_of_prefixLimit hk
  have htail := equal_tails_of_coalesce_of_meet hω hq hh hcoal hqmeet
  have hkcurve : ∀ j, toPlane (k j) ∉ wedgeCurve a h hω ha hh hext.left_ne_right := by
    intro j hcurve
    obtain ⟨n, hn, han | hhn⟩ :=
      (toPlane_mem_wedgeCurve_iff hω ha hh hext.left_ne_right).1 hcurve
    · exact hnc (coalesce_of_prefixLimit_meets hω ha hk han.symm)
    · have hin := PartC.le_curve_index_of_agree hah hn
      have hqeq : q (l + (n - i)) = h n := by
        rw [htail, Nat.add_sub_of_le hin]
      obtain ⟨hindex, hprefix⟩ := Glue.treeLike_of_mem_rays hω.2.2 hkr hq j
        (l + (n - i)) (hhn.symm.trans hqeq.symm)
      have hmeet : k l = a i :=
        (hprefix l (by omega)).trans (hqmeet.trans (hah i le_rfl).symm)
      exact hnc (coalesce_of_prefixLimit_meets hω ha hk hmeet)
  refine not_endsCCW_of_avoiding_connector hω hh ha hE hext hkr ?_ p ?_ ?_
  · intro j hj
    exact PartC.toPlane_notMem_wedgeCurve_of_not_agree hω hh ha hE hext
      (fun j hj => (hah j hj).symm) hEm j
      (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω hh ha hext.left_ne_right.symm hj)
  · intro z hz hline
    exact hpoff z hz ((toPlane_mem_wedgeCurve_swap_iff hω ha hh hext.left_ne_right).2
      (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω hh ha hext.left_ne_right.symm hline))
  · intro j hj
    exact hkcurve j ((toPlane_mem_wedgeCurve_swap_iff hω ha hh hext.left_ne_right).2
      (toPlane_mem_wedgeCurve_of_mem_lineOfRays hω hh ha hext.left_ne_right.symm hj))

end AhlbergHoffman.A2.PartB.Transfer
