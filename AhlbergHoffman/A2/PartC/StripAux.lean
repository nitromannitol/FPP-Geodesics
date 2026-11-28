/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripAuxForest
public import AhlbergHoffman.A2.PartC.StripAuxPlanar

/-!
# Ordered finite geodesics in a general-normal strip

The metric part provides an avoiding walk to an endpoint. Winding of the closed middle
path distinguishes the lower and upper endpoints. Quarter turns reduce every nonzero
normal to one whose first coordinate is positive.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open SimpleGraph Planar Set

/-- Transfer the winding at either endpoint to a vertex off the middle geodesic. -/
theorem stripClosure_winding_geodesic {ω : Config} (hω : IsMetricConfig ω)
    (φ : grid →g squareLattice) (hφ : Function.Injective φ)
    {ξ s t a b z : ℤ × ℤ} {p : grid.Walk s t} {q : grid.Walk a b}
    (hp : IsGeodesic ω p) (hq : IsGeodesic ω q) (hξ : 0 < ξ.1)
    (hab : dotZ ξ (φ a) < dotZ ξ (φ b)) {L R B c : ℤ}
    (hqstrip : ∀ x ∈ q.support, φ x ∈ strip ξ (φ a) (φ b))
    (hqbounds : ∀ x ∈ q.support, L + 1 < (φ x).1 ∧ (φ x).1 < R - 1)
    (hpstrip : ∀ x ∈ p.support, φ x ∈ strip ξ (φ a) (φ b))
    (hpbounds : ∀ x ∈ p.support, L + 1 < (φ x).1 ∧ (φ x).1 < R - 1 ∧ B < (φ x).2)
    (hsa : dotZ ξ (φ s) = dotZ ξ (φ a)) (htb : dotZ ξ (φ t) = dotZ ξ (φ b))
    (hsy : (φ s).2 ≠ (φ a).2) (hty : (φ t).2 ≠ (φ b).2)
    (hsc : (if (φ s).2 < (φ a).2 then (-1 : ℤ) else 0) = c)
    (htc : (if (φ t).2 < (φ b).2 then (-1 : ℤ) else 0) = c)
    (hz : z ∈ p.support) (hzq : z ∉ q.support) :
    winding (stripClosure (q.map φ) L R B) (φ z) = c := by
  let Q := q.map φ
  have hQstrip : ∀ x ∈ Q.support, x ∈ strip ξ (φ a) (φ b) := by
    intro x hx
    change x ∈ (q.map φ).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hqstrip y hy
  have hQL : ∀ x ∈ Q.support, L + 1 < x.1 := by
    intro x hx
    change x ∈ (q.map φ).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hqbounds y hy).1
  have hQR : ∀ x ∈ Q.support, x.1 < R - 1 := by
    intro x hx
    change x ∈ (q.map φ).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hqbounds y hy).2
  have haL := (hqbounds a (Walk.start_mem_support q)).1
  have hbR := (hqbounds b (Walk.end_mem_support q)).2
  have hnot : ∀ x, x ∉ q.support → φ x ∉ Q.support := by
    intro x hx hxQ
    change φ x ∈ (q.map φ).support at hxQ
    rw [Walk.support_map] at hxQ
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hxQ
    exact hx (hφ he ▸ hy)
  have havoid : ∀ {d} (r : grid.Walk z d), (∀ x ∈ r.support, x ∈ p.support) →
      (∀ x ∈ r.support, x ∉ q.support) →
      ∀ y ∈ (r.map φ).support, y ∉ (stripClosure Q L R B).support := by
    intro d r hrs hrq y hy
    rw [Walk.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hxp := hrs x hx
    have hbnd := hpbounds x hxp
    exact stripClosure_notMem hξ (by omega) (by omega) (by omega) (by omega) hbnd.2.2
      (hpstrip x hxp) (hnot x (hrq x hx))
  rcases strip_exists_endpoint_walk hω hp hq hz hzq with ⟨r, hrs, hrq⟩ | ⟨r, hrs, hrq⟩
  · have hs := hpbounds s (Walk.start_mem_support p)
    rw [winding_eq_of_walk (stripClosure Q L R B) (r.map φ) (havoid r hrs hrq)]
    exact (stripClosure_winding_start Q hξ hab hQstrip hQL hQR hs.1 hs.2.1 hs.2.2 hsa hsy
      (hnot s (hrq s (Walk.end_mem_support r)))).trans hsc
  · have ht := hpbounds t (Walk.end_mem_support p)
    rw [winding_eq_of_walk (stripClosure Q L R B) (r.map φ) (havoid r hrs hrq)]
    exact (stripClosure_winding_end Q hξ hab hQstrip hQL hQR ht.1 ht.2.1 ht.2.2 htb hty
      (hnot t (hrq t (Walk.end_mem_support r)))).trans htc

/-- Interval property after an injective lattice map, when both boundary heights increase
with the index and the first coordinate of the normal is positive. -/
theorem strip_interval_mapped {ω : Config} (hω : IsMetricConfig ω)
    (φ : grid →g squareLattice) (hφ : Function.Injective φ)
    {ξ : ℤ × ℤ} (hξ : 0 < ξ.1) {A C : ℤ} (hAC : A < C) {I : Set ℤ}
    {u v : ℤ → ℤ × ℤ} (p : ∀ i, grid.Walk (u i) (v i))
    (hp : ∀ i ∈ I, IsGeodesic ω (p i))
    (hstrip : ∀ i ∈ I, ∀ z ∈ (p i).support, A ≤ dotZ ξ (φ z) ∧ dotZ ξ (φ z) ≤ C)
    (hu : ∀ i, dotZ ξ (φ (u i)) = A) (hv : ∀ i, dotZ ξ (φ (v i)) = C)
    (huy : StrictMono (fun i => (φ (u i)).2)) (hvy : StrictMono (fun i => (φ (v i)).2)) :
    ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i < j → j < k →
      ∀ z ∈ (p i).support, z ∈ (p k).support → z ∈ (p j).support := by
  intro i hi j hj k hk hij hjk z hzi hzk
  classical
  by_contra hzj
  let K := ((p i).support ++ (p j).support ++ (p k).support).map φ
  obtain ⟨M, hM⟩ := exists_bound_list K (fun x => max (max x.1 (-x.1)) (-x.2))
  let L := -M - 3
  let R := M + 3
  let B := -M - 3
  have hbound : ∀ x ∈ K, L + 1 < x.1 ∧ x.1 < R - 1 ∧ B < x.2 := by
    intro x hx
    have hh := hM x hx
    have h1 := le_trans (le_max_left x.1 (-x.1))
      (le_max_left (max x.1 (-x.1)) (-x.2))
    have h2 := le_trans (le_max_right x.1 (-x.1))
      (le_max_left (max x.1 (-x.1)) (-x.2))
    have h3 := le_max_right (max x.1 (-x.1)) (-x.2)
    dsimp [L, R, B]
    omega
  have hbi : ∀ x ∈ (p i).support, L + 1 < (φ x).1 ∧ (φ x).1 < R - 1 ∧ B < (φ x).2 := by
    intro x hx
    apply hbound
    exact List.mem_map.2 ⟨x, by simp only [List.mem_append]; exact Or.inl (Or.inl hx), rfl⟩
  have hbj : ∀ x ∈ (p j).support, L + 1 < (φ x).1 ∧ (φ x).1 < R - 1 ∧ B < (φ x).2 := by
    intro x hx
    apply hbound
    exact List.mem_map.2 ⟨x, by simp only [List.mem_append]; exact Or.inl (Or.inr hx), rfl⟩
  have hbk : ∀ x ∈ (p k).support, L + 1 < (φ x).1 ∧ (φ x).1 < R - 1 ∧ B < (φ x).2 := by
    intro x hx
    apply hbound
    exact List.mem_map.2 ⟨x, by simp only [List.mem_append]; exact Or.inr hx, rfl⟩
  have hab : dotZ ξ (φ (u j)) < dotZ ξ (φ (v j)) := by rw [hu, hv]; exact hAC
  have hstr : ∀ n ∈ I, ∀ x ∈ (p n).support, φ x ∈ strip ξ (φ (u j)) (φ (v j)) := by
    intro n hn x hx
    change dotZ ξ (φ (u j)) ≤ dotZ ξ (φ x) ∧ dotZ ξ (φ x) ≤ dotZ ξ (φ (v j))
    rw [hu, hv]
    exact hstrip n hn x hx
  have hlow := stripClosure_winding_geodesic hω φ hφ (hp i hi) (hp j hj) hξ hab
    (hstr j hj) (fun x hx => ⟨(hbj x hx).1, (hbj x hx).2.1⟩) (hstr i hi) hbi
    ((hu i).trans (hu j).symm) ((hv i).trans (hv j).symm)
    (huy hij).ne (hvy hij).ne
    (by rw [ite_eq_left (huy hij)]) (by rw [ite_eq_left (hvy hij)]) hzi hzj
  have hhigh := stripClosure_winding_geodesic hω φ hφ (hp k hk) (hp j hj) hξ hab
    (hstr j hj) (fun x hx => ⟨(hbj x hx).1, (hbj x hx).2.1⟩) (hstr k hk) hbk
    ((hu k).trans (hu j).symm) ((hv k).trans (hv j).symm)
    (huy hjk).ne.symm (hvy hjk).ne.symm
    (by rw [ite_eq_right (not_lt_of_gt (huy hjk))])
    (by rw [ite_eq_right (not_lt_of_gt (hvy hjk))]) hzk hzj
  omega

/-- A quarter turn can make the first coordinate of a nonzero normal positive. The same
map preserves dot products and makes the heights of translated endpoints increase. -/
theorem strip_exists_rotation {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) :
    ∃ (φ : grid →g squareLattice) (ρ : ℤ × ℤ), Function.Injective φ ∧ 0 < ρ.1 ∧
      (∀ z, dotZ ρ (φ z) = dotZ ξ z) ∧
      ∀ (a : ℤ × ℤ) (i : ℤ), (φ (a + i • rotZ ξ)).2 = (φ a).2 + i * ρ.1 := by
  let φ₀ : grid →g squareLattice := ⟨id, fun h => Glue.grid_eq_squareLattice ▸ h⟩
  have hφ₀ : Function.Injective φ₀ := Function.injective_id
  have hrot : Function.Injective rot90Hom := rot90.injective
  have hcoord : ξ.1 ≠ 0 ∨ ξ.2 ≠ 0 := by
    by_contra h
    push Not at h
    have hg := hξ
    simp only [IsPrimitiveVec, h.1, h.2, Int.gcd_zero_left, Int.natAbs_zero] at hg
    omega
  rcases lt_trichotomy 0 ξ.1 with hx | hx | hx
  · refine ⟨φ₀, ξ, hφ₀, hx, fun z => rfl, ?_⟩
    intro a i
    change (a + i • rotZ ξ).2 = a.2 + i * ξ.1
    simp only [Prod.snd_add, Prod.smul_snd, rotZ, smul_eq_mul]
  · have hyne : ξ.2 ≠ 0 := hcoord.resolve_left (by omega)
    rcases lt_or_gt_of_ne hyne with hy | hy
    · refine ⟨rot90Hom.comp φ₀, rotZ ξ, hrot.comp hφ₀, ?_, ?_, ?_⟩
      · exact neg_pos.2 hy
      · intro z
        change dotZ (rotZ ξ) (rot90 z) = dotZ ξ z
        simp only [rot90_apply, dotZ, rotZ]
        ring
      · intro a i
        change (rot90 (a + i • rotZ ξ)).2 = (rot90 a).2 + i * (rotZ ξ).1
        simp only [rot90_apply, rotZ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    · refine ⟨rot90Hom.comp (rot90Hom.comp (rot90Hom.comp φ₀)),
        (ξ.2, -ξ.1), hrot.comp (hrot.comp (hrot.comp hφ₀)), hy, ?_, ?_⟩
      · intro z
        change dotZ (ξ.2, -ξ.1) (rot90 (rot90 (rot90 z))) = dotZ ξ z
        simp only [rot90_apply, dotZ]
        ring
      · intro a i
        change (rot90 (rot90 (rot90 (a + i • rotZ ξ)))).2 =
          (rot90 (rot90 (rot90 a))).2 + i * ξ.2
        simp only [rot90_apply, rotZ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
  · refine ⟨rot90Hom.comp (rot90Hom.comp φ₀), (-ξ.1, -ξ.2),
      hrot.comp (hrot.comp hφ₀), neg_pos.2 hx, ?_, ?_⟩
    · intro z
      change dotZ (-ξ.1, -ξ.2) (rot90 (rot90 z)) = dotZ ξ z
      simp only [rot90_apply, dotZ]
      ring
    · intro a i
      change (rot90 (rot90 (a + i • rotZ ξ))).2 = (rot90 (rot90 a)).2 + i * -ξ.1
      simp only [rot90_apply, rotZ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring

/-- The interval property in the original lattice coordinates. -/
theorem strip_interval_geodesic {ω : Config} (hω : IsMetricConfig ω) {ξ : ℤ × ℤ}
    (hξ : IsPrimitiveVec ξ) {u v : ℤ × ℤ} (huv : dotZ ξ u < dotZ ξ v) {I : Set ℤ}
    (p : ∀ i : ℤ, grid.Walk (u + i • rotZ ξ) (v + i • rotZ ξ))
    (hp : ∀ i ∈ I, IsGeodesic ω (p i))
    (hstrip : ∀ i ∈ I, ∀ z ∈ (p i).support, z ∈ strip ξ u v) :
    ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i < j → j < k →
      ∀ z ∈ (p i).support, z ∈ (p k).support → z ∈ (p j).support := by
  obtain ⟨φ, ρ, hφ, hρ, hdot, hheight⟩ := strip_exists_rotation hξ
  have hnormal (a : ℤ × ℤ) (i : ℤ) : dotZ ρ (φ (a + i • rotZ ξ)) = dotZ ξ a := by
    rw [hdot]
    simp only [dotZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      rotZ, smul_eq_mul]
    ring
  refine strip_interval_mapped hω φ hφ hρ huv p hp ?_ (hnormal u) (hnormal v) ?_ ?_
  · intro i hi z hz
    rw [hdot]
    exact hstrip i hi z hz
  · intro i j hij
    dsimp only
    rw [hheight, hheight]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hij hρ) _
  · intro i j hij
    dsimp only
    rw [hheight, hheight]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hij hρ) _

end AhlbergHoffman.A2.PartC
