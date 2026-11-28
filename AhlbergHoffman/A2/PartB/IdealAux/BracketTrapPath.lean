/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import AhlbergHoffman.A2.PartC.WedgeAux.AdditivityPath
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Finite geodesics and a ray starting on a reference

The intersection of a finite geodesic from `x` with the union of the forward reference
from `L i` and a geodesic ray from `L i` is an interval of the finite path. This uses
uniqueness, including when the finite path meets the two different arms.
-/

@[expose] public section

open Set SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem getVert_mem_ray_of_between {ω : Config} (hω : IsMetricConfig ω)
    {x y v : ℤ × ℤ} {p : grid.Walk x y} (hp : IsGeodesic ω p)
    {a : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v) {u t s : ℕ}
    (hut : u ≤ t) (hts : t ≤ s)
    (hu : p.getVert u ∈ range a) (hs' : p.getVert s ∈ range a) :
    p.getVert t ∈ range a := by
  obtain ⟨j, hj⟩ := hu
  obtain ⟨k, hk⟩ := hs'
  let r := Glue.rayPrefix a ha.2.1 (max j k)
  have hr : IsGeodesic ω r := Glue.isGeodesic_rayPrefix ha.2.1 ha.2.2 (max j k)
  have hu' : p.getVert u ∈ r.support := by
    rw [hj.symm, Glue.support_rayPrefix]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hs'' : p.getVert s ∈ r.support := by
    rw [hk.symm, Glue.support_rayPrefix]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  let q := (p.take s).drop u
  have hq : IsGeodesic ω q :=
    R418.Trap.isGeodesic_drop (R418.Trap.isGeodesic_take hp s) u
  have hqstart : (p.take s).getVert u = p.getVert u := by
    rw [Walk.take_getVert, min_eq_right (hut.trans hts)]
  have hqend : p.getVert s ∈ r.support := hs''
  have hsub := (PartC.strip_geodesic_subset hω hr hq (hqstart ▸ hu') hqend).1
  have htq : p.getVert t ∈ q.support := by
    have he : q.getVert (t - u) = p.getVert t := by
      simp only [q, Walk.drop_getVert, Walk.take_getVert]
      rw [Nat.add_sub_of_le hut, min_eq_right hts]
    exact he ▸ q.getVert_mem_support (t - u)
  have htr := hsub htq
  rw [Glue.support_rayPrefix] at htr
  obtain ⟨n, -, hn⟩ := List.mem_map.mp htr
  exact ⟨n, hn⟩

/-- The two arms have interval intersection with every finite geodesic from the
original reference root. The attachment need not give a geodesic from that root. -/
theorem getVert_mem_arms_of_between {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {p : grid.Walk x y} (hp : IsGeodesic ω p)
    {L a : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x) {i : ℕ}
    (ha : a ∈ rays ω (L i)) {u t s : ℕ}
    (hut : u ≤ t) (hts : t ≤ s) (hs : s ≤ p.length)
    (hu : p.getVert u ∈ range (fun n => L (i + n)) ∪ range a)
    (hs' : p.getVert s ∈ range (fun n => L (i + n)) ∪ range a) :
    p.getVert t ∈ range (fun n => L (i + n)) ∪ range a := by
  have mixed : ∀ e f, e ≤ p.length → f ≤ p.length →
      p.getVert e ∈ range (fun n => L (i + n)) → p.getVert f ∈ range a →
      min e f ≤ t → t ≤ max e f →
      p.getVert t ∈ range (fun n => L (i + n)) ∪ range a := by
    intro e f he hf ⟨j, hj⟩ hfa hmin hmax
    obtain ⟨heq, hpre⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hp hL he hj.symm
    have hie : i ≤ e := by omega
    have hia : p.getVert i ∈ range a := by
      exact ⟨0, ha.1.trans (hpre i hie).symm⟩
    by_cases ht : i ≤ t ∧ t ≤ e
    · exact Or.inl ⟨t - i, by
        change L (i + (t - i)) = p.getVert t
        rw [Nat.add_sub_of_le ht.1]
        exact (hpre t ht.2).symm⟩
    · right
      rcases le_total i f with hif | hfi
      · exact getVert_mem_ray_of_between hω hp ha (by omega) (by omega) hia hfa
      · exact getVert_mem_ray_of_between hω hp ha (by omega) (by omega) hfa hia
  rcases hu with hu | hu <;> rcases hs' with hs' | hs'
  · exact Or.inl (getVert_mem_ray_of_between hω hp (R418.Trap.mem_rays_suffix hL i)
      hut hts hu hs')
  · exact mixed u s (hut.trans (hts.trans hs)) hs hu hs' (by omega) (by omega)
  · exact mixed s u hs (hut.trans (hts.trans hs)) hs' hu (by omega) (by omega)
  · exact Or.inr (getVert_mem_ray_of_between hω hp ha hut hts hu hs')

/-- If the line has exactly these two arms, a finite geodesic whose endpoints are
weakly outside its right side has no vertex strictly on its right side. -/
theorem not_isRightOf_getVert_of_arms {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {p : grid.Walk x y} (hp : IsGeodesic ω p)
    {L a : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x) {i : ℕ}
    (ha : a ∈ rays ω (L i)) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : range ℓ = range (fun n => L (i + n)) ∪ range a)
    (hx : ¬ IsRightOf ℓ x) (hy : ¬ IsRightOf ℓ y) {t : ℕ} (ht : t ≤ p.length) :
    ¬ IsRightOf ℓ (p.getVert t) := by
  intro hright
  have htout : p.getVert t ∉ range ℓ := hright.notMem_range
  let g := PartC.walkExtension p
  have hge : ∀ n ≤ p.length, g n = p.getVert n :=
    fun n hn => PartC.walkExtension_eq p hn
  by_cases hbefore : ∃ u, u ≤ t ∧ p.getVert u ∈ range ℓ
  · obtain ⟨u, hut, hu⟩ := hbefore
    have hoff : ∀ j, t ≤ j → j ≤ p.length → g j ∉ range ℓ := by
      intro j htj hj hmem
      rw [hge j hj, hℓ] at hmem
      rw [hℓ] at hu
      exact htout (hℓ ▸ getVert_mem_arms_of_between hω hp hL ha hut htj hj hu hmem)
    have hend := (isRightOf_iff_of_seq (g := g) (PartC.walkExtension_adj p) ht hoff).1
      (by rwa [hge t ht])
    exact hy (by simpa only [hge p.length le_rfl, Walk.getVert_length] using hend)
  · have hoff : ∀ j, 0 ≤ j → j ≤ t → g j ∉ range ℓ := by
      intro j _ hj hmem
      exact hbefore ⟨j, hj, by rwa [hge j (hj.trans ht)] at hmem⟩
    have hstart := (isRightOf_iff_of_seq (g := g) (PartC.walkExtension_adj p) (Nat.zero_le t) hoff).2
      (by rwa [hge t ht])
    exact hx (by simpa only [hge 0 (Nat.zero_le _), Walk.getVert_zero] using hstart)

end AhlbergHoffman.A2.PartB.Ideal
