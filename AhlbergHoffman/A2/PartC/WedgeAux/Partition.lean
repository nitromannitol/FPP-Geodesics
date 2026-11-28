/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerCone

/-! # Cyclic partitions by rooted geodesic wedges -/

@[expose] public section

open Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

private theorem cyc_partition {α : Type*} [LinearOrder α] {a b c t : α}
    (habc : Cyc a b c) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) :
    Cyc a t b ∨ Cyc b t c ∨ Cyc c t a := by
  unfold Cyc at *
  grind

/-- The wedge depends on the two boundary rays, not on the choice of exterior reference. -/
theorem wedge_eq_of_exterior {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b E F : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hE : E ∈ rays ω x) (hF : F ∈ rays ω x)
    (hEext : EndsCCW b E a) (hFext : EndsCCW b F a) :
    wedge a b E hω ha hb hE (Or.inr hEext) = wedge a b F hω ha hb hF (Or.inr hFext) := by
  ext z
  rw [mem_wedge_iff_of_endsCCW hω ha hb hE hEext z,
    mem_wedge_iff_of_endsCCW hω ha hb hF hFext z]

/-- Replacing either boundary ray by an equal ray leaves the wedge unchanged. -/
theorem wedge_eq_of_boundary_eq {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a a' b b' E : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (ha' : a' ∈ rays ω x)
    (hb : b ∈ rays ω x) (hb' : b' ∈ rays ω x) (hE : E ∈ rays ω x)
    (hA : a = a') (hB : b = b') (hExt : EndsCCW b E a) (hExt' : EndsCCW b' E a') :
    wedge a b E hω ha hb hE (Or.inr hExt) = wedge a' b' E hω ha' hb' hE (Or.inr hExt') := by
  cases hA
  cases hB
  rfl

/-- Three consecutive sectors around a root cover every lattice point. -/
theorem three_wedges_cover {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (hccw : EndsCCW a b c) :
    wedge a b c hω ha hb hc (Or.inr hccw.rotate) ∪
      wedge b c a hω hb hc ha (Or.inr hccw.rotate.rotate) ∪
      wedge c a b hω hc ha hb (Or.inr hccw) = univ := by
  classical
  have hdist := hccw.distinct
  have habcTree := (endsCCW_iff_treeSBtw hω ha hb hc hdist.1 hdist.2.1 hdist.2.2).mp hccw
  have habc : Cyc (rayCode a) (rayCode b) (rayCode c) :=
    (treeSBtw_iff_cyc a b c).mp habcTree
  ext z
  simp only [mem_union, mem_univ, iff_true]
  by_cases hza : z ∈ range a
  · exact Or.inl (Or.inl (range_left_subset_wedge hω ha hb hc
      (Or.inr hccw.rotate) hza))
  by_cases hzb : z ∈ range b
  · exact Or.inl (Or.inl (range_right_subset_wedge hω ha hb hc
      (Or.inr hccw.rotate) hzb))
  by_cases hzc : z ∈ range c
  · exact Or.inr (range_left_subset_wedge hω hc ha hb
      (Or.inr hccw) hzc)
  have hnot (u v : ℕ → ℤ × ℤ) (hu : z ∉ range u) (hv : z ∉ range v) :
      z ∉ range u ∪ range v := by
    simpa only [mem_union, not_or] using And.intro hu hv
  obtain ⟨q, hq, -⟩ := hω.2.2 x z
  let g := walkExtension q
  have hga : rayCode a ≠ rayCode g :=
    (InnerCone.rayCode_walkExtension_ne hω ha q hza).symm
  have hgb : rayCode b ≠ rayCode g :=
    (InnerCone.rayCode_walkExtension_ne hω hb q hzb).symm
  have hgc : rayCode c ≠ rayCode g :=
    (InnerCone.rayCode_walkExtension_ne hω hc q hzc).symm
  have hpart := cyc_partition habc hga hgb hgc
  have hnotab := hnot a b hza hzb
  have hnotbc := hnot b c hzb hzc
  have hnotca := hnot c a hzc hza
  rcases hpart with h | h | h
  · have hr := (treeSBtw_iff_isRightOf_walkExtension hω ha hb hdist.1 q hq hnotab).mp
      (by simpa only [treeSBtw_iff_cyc] using h)
    exact Or.inl (Or.inl ((mem_wedge_iff_of_endsCCW hω ha hb hc hccw.rotate z).mpr
      (Or.inr (Or.inr hr))))
  · have hr := (treeSBtw_iff_isRightOf_walkExtension hω hb hc hdist.2.1 q hq hnotbc).mp
      (by simpa only [treeSBtw_iff_cyc] using h)
    exact Or.inl (Or.inr ((mem_wedge_iff_of_endsCCW hω hb hc ha hccw.rotate.rotate z).mpr
      (Or.inr (Or.inr hr))))
  · have hr := (treeSBtw_iff_isRightOf_walkExtension hω hc ha hdist.2.2.symm q hq hnotca).mp
      (by simpa only [treeSBtw_iff_cyc] using h)
    exact Or.inr ((mem_wedge_iff_of_endsCCW hω hc ha hb hccw z).mpr
      (Or.inr (Or.inr hr)))

end AhlbergHoffman.A2.PartC
