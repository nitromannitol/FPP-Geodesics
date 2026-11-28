/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapPath
public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapGeometry

/-! # The source side, the target side, and the geodesic trap -/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_source_not_right {ω : Config} (hω : IsMetricConfig ω)
    {x v : ℤ × ℤ} {A B E : ℕ → ℤ × ℤ}
    (hA : A ∈ rays ω v) (hB : B ∈ rays ω v) (hE : E ∈ rays ω x)
    (ho : EndsCCW B E A) (hEA : Disjoint (range E) (range A))
    (hEB : Disjoint (range E) (range B)) :
    ¬ IsRightOf (lineOfRays A B) x := by
  intro hx
  have he : IsRightOf (lineOfRays A B) (E 0) := hE.1.symm ▸ hx
  have hbetween := (Late.endsCCW_iff_isRightOf_of_disjoint
    (Glue.isRay_planar hω.1 hA.2) (Glue.isRay_planar hω.1 hB.2)
    (Glue.isRay_planar hω.1 hE.2) (hB.1.trans hA.1.symm)
    (Glue.treeLike_of_mem_rays hω.2.2 hA hB) ho.left_ne_right.symm hEA hEB).2 he
  exact ho.rotate.rotate.not_swap hbetween

theorem bracket_target_not_right {ω : Config} {x y : ℤ × ℤ}
    {r a d : ℕ → ℤ × ℤ} (hr : r ∈ rays ω y) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : range ℓ = range d ∪ range a) (hx : ¬ IsRightOf ℓ x)
    (p : grid.Walk x y) (hp : ∀ z ∈ p.support, z ∉ range ℓ)
    (hdr : Disjoint (range d) (range r))
    (har : Coalesce r a ∨ Disjoint (range r) (range a)) :
    ∀ᶠ n in atTop, ¬ IsRightOf ℓ (r n) := by
  rcases har with ⟨I, J, htail⟩ | hdisj
  · refine eventually_atTop.mpr ⟨I, fun n hn hright => ?_⟩
    have he : r n = a (J + (n - I)) := by
      simpa only [Nat.add_sub_of_le hn] using htail (n - I)
    exact hright.notMem_range (hℓ ▸ Or.inr ⟨_, he.symm⟩)
  · have hy : ¬ IsRightOf ℓ y := by
      let q := p.mapLe (le_of_eq Glue.grid_eq_squareLattice)
      have hq : ∀ z ∈ q.support, z ∉ range ℓ := by
        simpa only [q, Walk.support_mapLe_eq_support] using hp
      exact fun hy => hx ((isRightOf_iff_of_walk q hq).2 hy)
    refine Eventually.of_forall fun n hright => ?_
    have hoff : ∀ j, 0 ≤ j → j ≤ n → r j ∉ range ℓ := by
      intro j _ _ hm
      rw [hℓ] at hm
      rcases hm with hm | hm
      · exact disjoint_left.mp hdr hm ⟨j, rfl⟩
      · exact disjoint_left.mp hdisj ⟨j, rfl⟩ hm
    have hadj : ∀ j, squareLattice.Adj (r j) (r (j + 1)) :=
      fun j => Glue.grid_eq_squareLattice ▸ hr.2.1 j
    have h0 := (isRightOf_iff_of_seq hadj
      (Nat.zero_le n) hoff).2 hright
    exact hy (hr.1 ▸ h0)

theorem bracket_limit_not_right {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L a r k : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) {i : ℕ} (ha : a ∈ rays ω (L i))
    {ℓ : ℤ → ℤ × ℤ}
    (hℓ : range ℓ = range (fun n => L (i + n)) ∪ range a)
    (hx : ¬ IsRightOf ℓ x)
    (hr : ∀ᶠ n in atTop, ¬ IsRightOf ℓ (r n))
    (hk : IsGeodesicPrefixLimit ω x r k) : ∀ n, ¬ IsRightOf ℓ (k n) := by
  intro n hn
  obtain ⟨j, ⟨p, hp, hlen, hagree⟩, hj⟩ := ((hk n).and_eventually hr).exists
  exact not_isRightOf_getVert_of_arms hω hp hL ha hℓ hx hj hlen.le
    (by rwa [hagree n le_rfl])

theorem bracket_not_between_of_eventually_not_right {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {A B k : ℕ → ℤ × ℤ}
    (hA : A ∈ rays ω v) (hB : B ∈ rays ω v) (hk : k ∈ rays ω x)
    (hside : ∀ᶠ n in atTop, ¬ IsRightOf (lineOfRays A B) (k n)) : ¬ EndsCCW A k B := by
  intro ho
  have hnA : ¬ Coalesce k A :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hk.2)
      (Glue.isRay_planar hω.1 hA.2) ho.rotate
  have hnB : ¬ Coalesce k B := fun hc =>
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hB.2)
      (Glue.isRay_planar hω.1 hk.2) ho.rotate.rotate (PartA.coalesce_symmetric hc)
  obtain ⟨n, hn, hn'⟩ := (((Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays
    hω hA hB ho.left_ne_right hk hnA hnB).1 ho).and hside).exists
  exact hn' hn

end AhlbergHoffman.A2.PartB.Ideal
