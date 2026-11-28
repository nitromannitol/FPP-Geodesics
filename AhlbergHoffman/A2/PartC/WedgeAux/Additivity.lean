/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.AdditivityPath

/-! # Additivity of wedges in the rooted geodesic tree -/

@[expose] public section

open SimpleGraph AhlbergHoffman.Planar Set

namespace AhlbergHoffman.A2.PartC

private theorem cyc_additivity {α : Type*} [LinearOrder α] {a b c t : α}
    (h : Cyc a b c) (hne : t ≠ b) : Cyc a t c ↔ Cyc a t b ∨ Cyc b t c := by
  unfold Cyc at *
  grind

private theorem cyc_of_common_exterior {α : Type*} [LinearOrder α] {a b c e : α}
    (h : Cyc b e a) (h' : Cyc c e b) : Cyc a b c := by
  unfold Cyc at *
  grind

theorem treeSBtw_of_endsCCW {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (h : EndsCCW a b c) : TreeSBtw a b c :=
  (endsCCW_iff_treeSBtw hω ha hb hc h.rotate.left_ne_right.symm
    h.rotate.rotate.left_ne_right.symm h.left_ne_right).mp h

theorem range_left_subset_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b E : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : a = b ∨ EndsCCW b E a) : range a ⊆ wedge a b E hω ha hb hE hext := by
  by_cases heq : a = b
  · rw [wedge_of_eq hω ha hb hE hext heq]
  · rintro z ⟨n, rfl⟩
    exact (ray_vertices_mem_wedge hω ha hb hE hext heq n).1

theorem range_right_subset_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b E : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : a = b ∨ EndsCCW b E a) : range b ⊆ wedge a b E hω ha hb hE hext := by
  by_cases heq : a = b
  · rw [wedge_of_eq hω ha hb hE hext heq, heq]
  · rintro z ⟨n, rfl⟩
    exact (ray_vertices_mem_wedge hω ha hb hE hext heq n).2

theorem range_middle_subset_wedge {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c E : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW c E a)
    (htree : TreeSBtw a b c) : range b ⊆ wedge a c E hω ha hc hE (Or.inr hext) := by
  rintro z ⟨n, rfl⟩
  apply (mem_wedge_iff_of_endsCCW hω ha hc hE hext (b n)).mpr
  by_cases hza : b n ∈ range a
  · exact Or.inl hza
  by_cases hzc : b n ∈ range c
  · exact Or.inr (Or.inl hzc)
  right; right
  exact (treeSBtw_iff_isRightOf_lineOfRays hω ha hc hb hext.left_ne_right.symm
    (by simpa only [mem_union, not_or] using And.intro hza hzc)).mp htree

/-- The union formula for three ordered rays, including repeated boundary rays. -/
theorem wedge_eq_union {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c E : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hE : E ∈ rays ω x)
    (h01 : a = b ∨ EndsCCW b E a) (h12 : b = c ∨ EndsCCW c E b)
    (h02 : a = c ∨ EndsCCW c E a) :
    wedge a c E hω ha hc hE h02 =
      wedge a b E hω ha hb hE h01 ∪ wedge b c E hω hb hc hE h12 := by
  classical
  by_cases hab : a = b
  · subst b
    rw [wedge_of_eq hω ha hb hE h01 rfl]
    exact (union_eq_right.mpr (range_left_subset_wedge hω ha hc hE h02)).symm
  by_cases hbc : b = c
  · subst c
    rw [wedge_of_eq hω hb hc hE h12 rfl]
    exact (union_eq_left.mpr (range_right_subset_wedge hω ha hb hE h02)).symm
  have hex01 : EndsCCW b E a := h01.resolve_left hab
  have hex12 : EndsCCW c E b := h12.resolve_left hbc
  have htree : TreeSBtw a b c := by
    rw [treeSBtw_iff_cyc]
    exact cyc_of_common_exterior (treeSBtw_of_endsCCW hω hb hE ha hex01)
      (treeSBtw_of_endsCCW hω hc hE hb hex12)
  have hac : a ≠ c := by
    intro heq
    apply hex01.not_swap
    simpa only [heq] using hex12.rotate.rotate
  have hex02 : EndsCCW c E a := h02.resolve_left hac
  ext z
  by_cases hza : z ∈ range a
  · exact iff_of_true (range_left_subset_wedge hω ha hc hE h02 hza)
      (Or.inl (range_left_subset_wedge hω ha hb hE h01 hza))
  by_cases hzb : z ∈ range b
  · exact iff_of_true (range_middle_subset_wedge hω ha hb hc hE hex02 htree hzb)
      (Or.inl (range_right_subset_wedge hω ha hb hE h01 hzb))
  by_cases hzc : z ∈ range c
  · exact iff_of_true (range_right_subset_wedge hω ha hc hE h02 hzc)
      (Or.inr (range_right_subset_wedge hω hb hc hE h12 hzc))
  obtain ⟨q, hq, -⟩ := hω.2.2 x z
  have hnot (u v : ℕ → ℤ × ℤ) (hu : z ∉ range u) (hv : z ∉ range v) :
      z ∉ range u ∪ range v := by simpa only [mem_union, not_or] using And.intro hu hv
  have hcode : rayCode (walkExtension q) ≠ rayCode b := by
    intro heq
    have hext : walkExtension q = b := eq_of_rayCode_eq (walkExtension_adj q)
      (Glue.isRay_planar hω.1 hb.2).adj
      (by rw [walkExtension_eq q (Nat.zero_le _), Walk.getVert_zero, hb.1]) heq
    apply hzb
    refine ⟨q.length, ?_⟩
    have hend := congrFun hext q.length
    rw [walkExtension_eq q le_rfl, Walk.getVert_length] at hend
    exact hend.symm
  rw [mem_union, mem_wedge_iff_of_endsCCW hω ha hc hE hex02,
    mem_wedge_iff_of_endsCCW hω ha hb hE hex01,
    mem_wedge_iff_of_endsCCW hω hb hc hE hex12]
  simp only [hza, hzb, hzc, false_or]
  rw [← treeSBtw_iff_isRightOf_walkExtension hω ha hc hac q hq (hnot a c hza hzc),
    ← treeSBtw_iff_isRightOf_walkExtension hω ha hb hab q hq (hnot a b hza hzb),
    ← treeSBtw_iff_isRightOf_walkExtension hω hb hc hbc q hq (hnot b c hzb hzc)]
  exact cyc_additivity htree hcode

end AhlbergHoffman.A2.PartC
