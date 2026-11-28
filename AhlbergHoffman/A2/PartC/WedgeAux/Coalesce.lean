/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Coalesce.FarSides
public import AhlbergHoffman.A2.PartC.WedgeAux.Coalesce.LineMatch

/-! # Wedges with coalescing boundary rays agree far from the origin -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman AhlbergHoffman.Planar

/-- Outside a box containing the stem, the vertices of the two rays are the vertices of the line. -/
theorem coalesce_stem_off {Rm Rp : ℕ → ℤ × ℤ} (h0 : Rm 0 = Rp 0) (hne : Rm ≠ Rp) {r : ℤ}
    (hb : ∀ k ≤ splitIndex Rm Rp, InBox r (Rm k)) {w : ℤ × ℤ} (hw : ¬ InBox r w)
    (h : w ∈ Set.range Rm ∨ w ∈ Set.range Rp) : w ∈ Set.range (lineOfRays Rm Rp) := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases hk : k ≤ splitIndex Rm Rp
    · exact (hw (hb k hk)).elim
    · refine ⟨-((k - splitIndex Rm Rp : ℕ) : ℤ), ?_⟩
      rw [lineOfRays_neg' h0 hne]
      congr 1; omega
  · by_cases hk : k ≤ splitIndex Rm Rp
    · have := (splitIndex_spec h0 hne).1 k hk
      exact (hw (this ▸ hb k hk)).elim
    · refine ⟨((k - splitIndex Rm Rp : ℕ) : ℤ), ?_⟩
      rw [lineOfRays_natCast]
      congr 1; omega

theorem coalesce_line_box {Rm Rp : ℕ → ℤ × ℤ} {r : ℤ} {M : ℕ}
    (hm : ∀ k ≤ M, InBox r (Rm k)) (hp : ∀ k ≤ M, InBox r (Rp k)) {n : ℤ}
    (hn : splitIndex Rm Rp + n.natAbs ≤ M) : InBox r (lineOfRays Rm Rp n) := by
  unfold lineOfRays
  split_ifs with h
  · exact hp _ (by omega)
  · exact hm _ (by omega)

theorem coalesce_isLine {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {Rm Rp : ℕ → ℤ × ℤ}
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) :
    IsLine squareLattice (lineOfRays Rm Rp) :=
  isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2)
    (hRm.1.trans hRp.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne

theorem exists_radius_mem_wedge_iff_of_coalesce {ω : Config} (hω : IsMetricConfig ω) {x y : ℤ × ℤ}
    {Rm Rp E Rm' Rp' E' : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hRm' : Rm' ∈ rays ω y) (hRp' : Rp' ∈ rays ω y) (hE' : E' ∈ rays ω y)
    (hext : EndsCCW Rp E Rm) (hext' : EndsCCW Rp' E' Rm')
    (hcm : Coalesce Rm Rm') (hcp : Coalesce Rp Rp') :
    ∃ S : ℝ, ∀ v : ℤ × ℤ, S ≤ ‖toPlane v‖ →
      (v ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) ↔
        v ∈ wedge Rm' Rp' E' hω hRm' hRp' hE' (Or.inr hext')) := by
  have hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hne' : Rm' ≠ Rp' := hext'.left_ne_right.symm
  have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have h0' : Rm' 0 = Rp' 0 := hRm'.1.trans hRp'.1.symm
  have hline := coalesce_isLine hω hRm hRp hne
  have hline' := coalesce_isLine hω hRm' hRp' hne'
  have hnb := not_isLeftOf_and_isRightOf_lineOfRays hω hRm hRp hne
  have hnb' := not_isLeftOf_and_isRightOf_lineOfRays hω hRm' hRp' hne'
  obtain ⟨N, hN⟩ := coalesce_line_match h0 hne h0' hne' hcm hcp
  obtain ⟨N2, hN2⟩ := coalesce_line_match h0' hne' h0 hne (coalesce_symm hcm) (coalesce_symm hcp)
  set s := splitIndex Rm Rp with hs
  set s' := splitIndex Rm' Rp' with hs'
  obtain ⟨r1, hr1, b1⟩ := coalesce_exists_box Rm (s + s' + N + N2)
  obtain ⟨r2, hr2, b2⟩ := coalesce_exists_box Rp (s + s' + N + N2)
  obtain ⟨r3, hr3, b3⟩ := coalesce_exists_box Rm' (s + s' + N + N2)
  obtain ⟨r4, hr4, b4⟩ := coalesce_exists_box Rp' (s + s' + N + N2)
  set r : ℤ := max (max r1 r2) (max r3 r4) with hr
  have hrpos : 0 < r := lt_of_lt_of_le hr1 ((le_max_left _ _).trans (le_max_left _ _))
  have c1 : ∀ k ≤ s + s' + N + N2, InBox r (Rm k) := fun k hk =>
    coalesce_inBox_mono ((le_max_left _ _).trans (le_max_left _ _)) (b1 k hk)
  have c2 : ∀ k ≤ s + s' + N + N2, InBox r (Rp k) := fun k hk =>
    coalesce_inBox_mono ((le_max_right _ _).trans (le_max_left _ _)) (b2 k hk)
  have c3 : ∀ k ≤ s + s' + N + N2, InBox r (Rm' k) := fun k hk =>
    coalesce_inBox_mono ((le_max_left _ _).trans (le_max_right _ _)) (b3 k hk)
  have c4 : ∀ k ≤ s + s' + N + N2, InBox r (Rp' k) := fun k hk =>
    coalesce_inBox_mono ((le_max_right _ _).trans (le_max_right _ _)) (b4 k hk)
  have hmatch : ∀ n, ¬ InBox r (lineOfRays Rm Rp n) → ∃ n', lineOfRays Rm' Rp' n' =
      lineOfRays Rm Rp n ∧ lineOfRays Rm' Rp' (n' - 1) = lineOfRays Rm Rp (n - 1) ∧
      lineOfRays Rm' Rp' (n' + 1) = lineOfRays Rm Rp (n + 1) := by
    intro n hn
    apply hN
    by_contra hlt
    rw [← Int.natCast_natAbs] at hlt
    exact hn (coalesce_line_box c1 c2 (by omega))
  have hmatch' : ∀ n, ¬ InBox r (lineOfRays Rm' Rp' n) → ∃ n', lineOfRays Rm Rp n' =
      lineOfRays Rm' Rp' n ∧ lineOfRays Rm Rp (n' - 1) = lineOfRays Rm' Rp' (n - 1) ∧
      lineOfRays Rm Rp (n' + 1) = lineOfRays Rm' Rp' (n + 1) := by
    intro n hn
    apply hN2
    by_contra hlt
    rw [← Int.natCast_natAbs] at hlt
    exact hn (coalesce_line_box c3 c4 (by omega))
  have hA : ∀ w, ¬ InBox r w →
      (w ∈ Set.range (lineOfRays Rm Rp) ↔ w ∈ Set.range (lineOfRays Rm' Rp')) := by
    intro w hw
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨n', e, -⟩ := hmatch n hw
      exact ⟨n', e⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨n', e, -⟩ := hmatch' n hw
      exact ⟨n', e⟩
  obtain ⟨n0, hn0⟩ : ∃ n, ¬ InBox r (lineOfRays Rm Rp n) := by
    by_contra h
    push Not at h
    exact (Set.infinite_of_injective_forall_mem hline.injective h)
      (coalesce_finite_inBox r)
  refine ⟨2 * r, fun v hv => ?_⟩
  have hvo : ¬ InBox r v := coalesce_not_inBox_of_norm hv
  rw [mem_wedge_iff_of_endsCCW hω hRm hRp hE hext, mem_wedge_iff_of_endsCCW hω hRm' hRp' hE' hext']
  by_cases hvl : v ∈ Set.range (lineOfRays Rm Rp)
  · have hvl' := (hA v hvo).1 hvl
    have L : v ∈ Set.range Rm ∨ v ∈ Set.range Rp ∨ IsRightOf (lineOfRays Rm Rp) v := by
      rcases range_lineOfRays_subset Rm Rp hvl with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have L' : v ∈ Set.range Rm' ∨ v ∈ Set.range Rp' ∨ IsRightOf (lineOfRays Rm' Rp') v := by
      rcases range_lineOfRays_subset Rm' Rp' hvl' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    exact ⟨fun _ => L', fun _ => L⟩
  · have hvl' : v ∉ Set.range (lineOfRays Rm' Rp') := fun h => hvl ((hA v hvo).2 h)
    have n1 : v ∉ Set.range Rm ∧ v ∉ Set.range Rp := by
      refine ⟨fun h => hvl (coalesce_stem_off h0 hne (r := r) (fun k hk => c1 k (by omega))
        hvo (Or.inl h)), fun h => hvl (coalesce_stem_off h0 hne (r := r)
        (fun k hk => c1 k (by omega)) hvo (Or.inr h))⟩
    have n2 : v ∉ Set.range Rm' ∧ v ∉ Set.range Rp' := by
      refine ⟨fun h => hvl' (coalesce_stem_off h0' hne' (r := r) (fun k hk => c3 k (by omega))
        hvo (Or.inl h)), fun h => hvl' (coalesce_stem_off h0' hne' (r := r)
        (fun k hk => c3 k (by omega)) hvo (Or.inr h))⟩
    have key := coalesce_isRightOf_iff_of_step hline hline' hnb hnb' hmatch hA
      ⟨n0, rfl⟩ v (coalesceExt_reach hvo hn0) hvo hvl
    simp only [n1.1, n1.2, n2.1, n2.2, false_or]
    exact key

end AhlbergHoffman.A2.PartC
