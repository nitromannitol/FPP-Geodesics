/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity

/-! # Four wedges at a common root

The exterior references may differ from wedge to wedge. The proof uses the finite-geodesic
test for a wedge side and the circular order of four ray codes.
-/

@[expose] public section

open Set AhlbergHoffman.Planar SimpleGraph

namespace AhlbergHoffman.A2.PartC.Barrier

private theorem cyc_four_cover {α : Type*} [LinearOrder α] {a b c d t : α}
    (hab : a ≠ b)
    (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) (htd : t ≠ d) :
    Cyc a t b ∨ Cyc b t c ∨ Cyc c t d ∨ Cyc d t a := by
  unfold Cyc at *
  grind

private theorem walkExtension_code_ne {ω : Config} (hω : IsMetricConfig ω)
    {x z : ℤ × ℤ} {a : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (q : grid.Walk x z) (hz : z ∉ range a) :
    rayCode (walkExtension q) ≠ rayCode a := by
  intro hcode
  have heq : walkExtension q = a := eq_of_rayCode_eq (walkExtension_adj q)
    (Glue.isRay_planar hω.1 ha.2).adj
    (by rw [walkExtension_eq q (Nat.zero_le _), Walk.getVert_zero, ha.1]) hcode
  apply hz
  refine ⟨q.length, ?_⟩
  have hend := congrFun heq q.length
  rw [walkExtension_eq q le_rfl, Walk.getVert_length] at hend
  exact hend.symm

/-- Four cyclically ordered rays cover the lattice by their successive wedges, with any
valid exterior reference for each wedge. Overlap on boundary rays and stems is permitted. -/
theorem mem_four_wedges {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c d Eab Ebc Ecd Eda : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (hEab : Eab ∈ rays ω x) (hEbc : Ebc ∈ rays ω x)
    (hEcd : Ecd ∈ rays ω x) (hEda : Eda ∈ rays ω x)
    (hab : EndsCCW b Eab a) (hbc : EndsCCW c Ebc b)
    (hcd : EndsCCW d Ecd c) (hda : EndsCCW a Eda d) (z : ℤ × ℤ) :
    z ∈ wedge a b Eab hω ha hb hEab (Or.inr hab) ∨
      z ∈ wedge b c Ebc hω hb hc hEbc (Or.inr hbc) ∨
      z ∈ wedge c d Ecd hω hc hd hEcd (Or.inr hcd) ∨
      z ∈ wedge d a Eda hω hd ha hEda (Or.inr hda) := by
  by_cases hza : z ∈ range a
  · exact Or.inl (range_left_subset_wedge hω ha hb hEab (Or.inr hab) hza)
  by_cases hzb : z ∈ range b
  · exact Or.inl (range_right_subset_wedge hω ha hb hEab (Or.inr hab) hzb)
  by_cases hzc : z ∈ range c
  · exact Or.inr (Or.inl (range_right_subset_wedge hω hb hc hEbc (Or.inr hbc) hzc))
  by_cases hzd : z ∈ range d
  · exact Or.inr (Or.inr (Or.inl (range_right_subset_wedge hω hc hd hEcd (Or.inr hcd) hzd)))
  obtain ⟨q, hq, -⟩ := hω.2.2 x z
  have hnot (u v : ℕ → ℤ × ℤ) (hu : z ∉ range u) (hv : z ∉ range v) :
      z ∉ range u ∪ range v := by
    simpa only [mem_union, not_or] using And.intro hu hv
  rw [mem_wedge_iff_of_endsCCW hω ha hb hEab hab,
    mem_wedge_iff_of_endsCCW hω hb hc hEbc hbc,
    mem_wedge_iff_of_endsCCW hω hc hd hEcd hcd,
    mem_wedge_iff_of_endsCCW hω hd ha hEda hda]
  simp only [hza, hzb, hzc, hzd, false_or]
  rw [← treeSBtw_iff_isRightOf_walkExtension hω ha hb hab.left_ne_right.symm q hq
      (hnot a b hza hzb),
    ← treeSBtw_iff_isRightOf_walkExtension hω hb hc hbc.left_ne_right.symm q hq
      (hnot b c hzb hzc),
    ← treeSBtw_iff_isRightOf_walkExtension hω hc hd hcd.left_ne_right.symm q hq
      (hnot c d hzc hzd),
    ← treeSBtw_iff_isRightOf_walkExtension hω hd ha hda.left_ne_right.symm q hq
      (hnot d a hzd hza)]
  have hcode : rayCode a ≠ rayCode b := by
    have h := treeSBtw_of_endsCCW hω hb hEab ha hab
    change Cyc (rayCode b) (rayCode Eab) (rayCode a) at h
    intro heq
    rcases h with ⟨h₁, h₂⟩ | ⟨_, h₂⟩ | ⟨h₁, _⟩
    · exact (ne_of_lt (h₁.trans h₂)) heq.symm
    · exact (ne_of_lt h₂) heq
    · exact (ne_of_lt h₁) heq
  exact cyc_four_cover hcode
    (walkExtension_code_ne hω ha q hza) (walkExtension_code_ne hω hb q hzb)
    (walkExtension_code_ne hω hc q hzc) (walkExtension_code_ne hω hd q hzd)

end AhlbergHoffman.A2.PartC.Barrier
