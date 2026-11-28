/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Wedge
public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import AhlbergHoffman.A2.PartC.CompactnessAuxFinite
public import Mathlib.Data.Fintype.Prod

/-! # Finite paths in the expectation argument

On the metric event a marked geodesic splits into its two arms. Confining
the arms to wedges with a transverse cone bound excludes every other
mark on the transversal. For geodesics satisfying that exclusion, a mark
between two specified mergers determines its merger pair injectively.
-/

@[expose] public section

open Set SimpleGraph

namespace AhlbergHoffman.A2.PartC

theorem expectation_geoSet_subset_of_endpoints {ω : Config} (hω : IsMetricConfig ω)
    {u v a b : ℤ × ℤ} (ha : a ∈ geoSet ω u v) (hb : b ∈ geoSet ω u v) :
    geoSet ω a b ⊆ geoSet ω u v := by
  obtain ⟨p, -, hp, -, hset⟩ := geoSet_eq_support hω u v
  rw [hset] at ha hb ⊢
  rintro z ⟨q, hq, hz⟩
  exact (strip_geodesic_subset hω hp hq ha hb).1 hz

theorem expectation_geoSet_split {ω : Config} (hω : IsMetricConfig ω)
    {u v x : ℤ × ℤ} (hx : x ∈ geoSet ω u v) :
    geoSet ω u v = geoSet ω x u ∪ geoSet ω x v := by
  obtain ⟨p, -, hp, -, hset⟩ := geoSet_eq_support hω u v
  have hxp : x ∈ p.support := by simpa only [hset, mem_ofPred_eq] using hx
  apply Subset.antisymm
  · intro z hz
    have hzp : z ∈ p.support := by simpa only [hset, mem_ofPred_eq] using hz
    rw [← p.take_spec hxp, Walk.mem_support_append_iff] at hzp
    rcases hzp with hleft | hright
    · exact Or.inl ⟨(p.takeUntil x hxp).reverse,
        strip_isGeodesic_reverse (strip_isGeodesic_subwalk hω hp
          (Walk.isSubwalk_takeUntil p hxp)),
        by simpa only [Walk.support_reverse, List.mem_reverse] using hleft⟩
    · exact Or.inr ⟨p.dropUntil x hxp, strip_isGeodesic_subwalk hω hp
        (Walk.isSubwalk_dropUntil p hxp), hright⟩
  · apply union_subset
    · exact expectation_geoSet_subset_of_endpoints hω hx ⟨p, hp, p.start_mem_support⟩
    · exact expectation_geoSet_subset_of_endpoints hω hx ⟨p, hp, p.end_mem_support⟩

theorem expectation_geoSet_subset_wedge_union {ω : Config} (hω : IsMetricConfig ω)
    {x u v : ℤ × ℤ} {Rm Rp E Sm Sp F : ℕ → ℤ × ℤ}
    (hm : Rm ∈ rays ω x) (hp : Rp ∈ rays ω x) (he : E ∈ rays ω x)
    (hsm : Sm ∈ rays ω x) (hsp : Sp ∈ rays ω x) (hf : F ∈ rays ω x)
    (hr : Rm = Rp ∨ EndsCCW Rp E Rm) (hs : Sm = Sp ∨ EndsCCW Sp F Sm)
    (hx : x ∈ geoSet ω u v)
    (hu : u ∈ wedge Rm Rp E hω hm hp he hr)
    (hv : v ∈ wedge Sm Sp F hω hsm hsp hf hs) :
    geoSet ω u v ⊆
      wedge Rm Rp E hω hm hp he hr ∪ wedge Sm Sp F hω hsm hsp hf hs := by
  rw [expectation_geoSet_split hω hx]
  exact union_subset_union (geoSet_subset_wedge hω hm hp he hr hu)
    (geoSet_subset_wedge hω hsm hsp hf hs hv)

/-- The cone estimate is needed only at the displacement to the other mark. -/
theorem expectation_no_visit_of_cone {ω : Config} {x y u v : ℤ × ℤ}
    {C D : Set (ℤ × ℤ)} {ξ : ℤ × ℤ} {ρ c : ℝ}
    (hconf : geoSet ω u v ⊆ C ∪ D)
    (hcone : ∀ z ∈ C ∪ D, ρ ≤ ‖toPlane (z - x)‖ →
      c * ‖toPlane (z - x)‖ ≤ |(dotZ ξ (z - x) : ℝ)|)
    (hc : 0 < c) (hy : ρ ≤ ‖toPlane (y - x)‖)
    (hypos : 0 < ‖toPlane (y - x)‖) (htrans : dotZ ξ (y - x) = 0) :
    y ∉ geoSet ω u v := by
  intro hygeo
  have hbound := hcone y (hconf hygeo) hy
  rw [htrans, Int.cast_zero, abs_zero] at hbound
  exact (not_le_of_gt (mul_pos hc hypos)) hbound

theorem expectation_vertex_between_mem_geoSet {ω : Config}
    {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    p.getVert b ∈ geoSet ω (p.getVert a) (p.getVert c) := by
  let q := finiteGeodesicSegment p a c (hab.trans hbc)
  refine ⟨q, isGeodesic_finiteGeodesicSegment hp (hab.trans hbc), ?_⟩
  have hvert : q.getVert (b - a) = p.getVert b := by
    rw [finiteGeodesicSegment_getVert p (hab.trans hbc) (Nat.sub_le_sub_right hbc a),
      Nat.add_sub_cancel' hab]
  exact hvert ▸ q.getVert_mem_support (b - a)

/-- Distinct retained marks cannot be assigned the same ordered merger pair. -/
theorem expectation_card_le_merger_pairs {ι S T : Type*} [Fintype S] [Fintype T]
    {ω : Config} (hω : IsMetricConfig ω) (I : Finset ι)
    (x u v : ι → ℤ × ℤ) (left : S → ℤ × ℤ) (right : T → ℤ × ℤ)
    (label : ι → S × T)
    (hleft : ∀ i ∈ I, left (label i).1 ∈ geoSet ω (u i) (v i))
    (hright : ∀ i ∈ I, right (label i).2 ∈ geoSet ω (u i) (v i))
    (hbetween : ∀ i ∈ I,
      x i ∈ geoSet ω (left (label i).1) (right (label i).2))
    (hno : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → x j ∉ geoSet ω (u i) (v i)) :
    I.card ≤ Fintype.card S * Fintype.card T := by
  classical
  have hinj : (I : Set ι).InjOn label := by
    intro i hi j hj heq
    by_contra hij
    apply hno i hi j hj hij
    apply expectation_geoSet_subset_of_endpoints hω (hleft i hi) (hright i hi)
    simpa only [heq] using hbetween j hj
  have hcard := Finset.card_le_card_of_injOn label
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Finset.card_univ, Fintype.card_prod] using hcard

end AhlbergHoffman.A2.PartC
