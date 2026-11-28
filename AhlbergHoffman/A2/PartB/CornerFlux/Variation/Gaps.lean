/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Affine
public import Mathlib.Topology.Order.Monotone

/-! # Nearest closed parameters and global affine filling -/

@[expose] public section

open Set
open scoped Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

noncomputable def parameterGapLeft (K : Set ℝ) (t : ℝ) : ℝ := sSup (K ∩ Iic t)
noncomputable def parameterGapRight (K : Set ℝ) (t : ℝ) : ℝ := sInf (K ∩ Ici t)

theorem parameterGapLeft_eq_of_mem {K : Set ℝ} {t : ℝ} (ht : t ∈ K) :
    parameterGapLeft K t = t := by
  apply le_antisymm
  · exact csSup_le ⟨t, ht, le_rfl⟩ (fun _ hx => hx.2)
  · exact le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨ht, le_rfl⟩

theorem parameterGapRight_eq_of_mem {K : Set ℝ} {t : ℝ} (ht : t ∈ K) :
    parameterGapRight K t = t := by
  apply le_antisymm
  · exact csInf_le ⟨t, fun _ hx => hx.2⟩ ⟨ht, le_rfl⟩
  · exact le_csInf ⟨t, ht, le_rfl⟩ (fun _ hx => hx.2)

/-- Both nearest parameters exist, belong to the closed set, and bracket the
given point whenever two selected parameters bracket it. -/
theorem parameterGap_bracket {K : Set ℝ} (hK : IsClosed K) {a b t : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (ht : t ∈ Icc a b) :
    parameterGapLeft K t ∈ K ∧ parameterGapRight K t ∈ K ∧
      a ≤ parameterGapLeft K t ∧ parameterGapLeft K t ≤ t ∧
      t ≤ parameterGapRight K t ∧ parameterGapRight K t ≤ b := by
  have hleft := (hK.inter isClosed_Iic).csSup_mem ⟨a, ha, ht.1⟩ ⟨t, fun _ hx => hx.2⟩
  have hright := (hK.inter isClosed_Ici).csInf_mem ⟨b, hb, ht.2⟩ ⟨t, fun _ hx => hx.2⟩
  exact ⟨hleft.1, hright.1, le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨ha, ht.1⟩,
    hleft.2, hright.2, csInf_le ⟨t, fun _ hx => hx.2⟩ ⟨hb, ht.2⟩⟩

/-- Away from the closed set the nearest parameters are the endpoints of a
genuine complementary interval. -/
theorem parameterGap_open {K : Set ℝ} (hK : IsClosed K) {a b t : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (ht : t ∈ Icc a b) (htK : t ∉ K) :
    parameterGapLeft K t < t ∧ t < parameterGapRight K t ∧
      Ioo (parameterGapLeft K t) (parameterGapRight K t) ∩ K = ∅ := by
  obtain ⟨hlK, hrK, _, hlt, htr, _⟩ := parameterGap_bracket hK ha hb ht
  refine ⟨lt_of_le_of_ne hlt (fun he => htK (he ▸ hlK)),
    lt_of_le_of_ne htr (fun he => htK (he.symm ▸ hrK)), ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro r ⟨⟨hlr, hrr⟩, hr⟩
  rcases le_total r t with hrt | htr'
  · exact (not_le_of_gt hlr) (le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨hr, hrt⟩)
  · exact (not_le_of_gt hrr) (csInf_le ⟨t, fun _ hx => hx.2⟩ ⟨hr, htr'⟩)

/-- Inside a specified complementary interval these formulas recover exactly
its specified endpoints. -/
theorem parameterGap_eq_of_gap {K : Set ℝ} {s t r : ℝ} (hs : s ∈ K) (ht : t ∈ K)
    (hgap : Ioo s t ∩ K = ∅) (hr : r ∈ Ioo s t) :
    parameterGapLeft K r = s ∧ parameterGapRight K r = t := by
  constructor
  · apply le_antisymm
    · apply csSup_le (s := K ∩ Iic r) ⟨s, hs, hr.1.le⟩
      intro u hu
      by_contra h
      have hmem : u ∈ Ioo s t ∩ K := ⟨⟨lt_of_not_ge h, hu.2.trans_lt hr.2⟩, hu.1⟩
      rw [hgap] at hmem
      exact hmem
    · exact le_csSup ⟨r, fun _ hx => hx.2⟩ ⟨hs, hr.1.le⟩
  · apply le_antisymm
    · exact csInf_le ⟨r, fun _ hx => hx.2⟩ ⟨ht, hr.2.le⟩
    · apply le_csInf (s := K ∩ Ici r) ⟨t, ht, hr.2.le⟩
      intro u hu
      by_contra h
      have hmem : u ∈ Ioo s t ∩ K := ⟨⟨hr.1.trans_le hu.2, lt_of_not_ge h⟩, hu.1⟩
      rw [hgap] at hmem
      exact hmem

/-- Affine filling on the closed interval, extended constantly outside it by
clipping to the endpoints. -/
noncomputable def fillCocycle (K : Set ℝ) (F : ℝ → Cocycle) (a b t : ℝ) : Cocycle :=
  let r := max a (min t b)
  let l := parameterGapLeft K r
  let u := parameterGapRight K r
  if l = u then F l else affineCocycle l u (F l) (F u) r

theorem fillCocycle_eq_of_mem {K : Set ℝ} {F : ℝ → Cocycle} {a b t : ℝ}
    (ht : t ∈ K) (htab : t ∈ Icc a b) : fillCocycle K F a b t = F t := by
  simp only [fillCocycle, min_eq_left htab.2, max_eq_right htab.1,
    parameterGapLeft_eq_of_mem ht, parameterGapRight_eq_of_mem ht, ite_true]

/-- The global filling preserves additivity and domination throughout the
closed interval. -/
theorem fillCocycle_additive_dominated {ω : Config} {K : Set ℝ} {F : ℝ → Cocycle}
    (hK : IsClosed K) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hF : ∀ t ∈ K, Additive (F t) ∧ IsDominated ω (F t)) {t : ℝ} (ht : t ∈ Icc a b) :
    Additive (fillCocycle K F a b t) ∧ IsDominated ω (fillCocycle K F a b t) := by
  by_cases htK : t ∈ K
  · rw [fillCocycle_eq_of_mem htK ht]
    exact hF t htK
  · obtain ⟨hlK, hrK, _, hlt, htr, _⟩ := parameterGap_bracket hK ha hb ht
    obtain ⟨hlt', htr', _⟩ := parameterGap_open hK ha hb ht htK
    have hlr := hlt'.trans htr'
    simp only [fillCocycle, min_eq_left ht.2, max_eq_right ht.1, ite_eq_right hlr.ne]
    exact ⟨additive_affineCocycle (hF _ hlK).1 (hF _ hrK).1 t,
      dominated_affineCocycle hlr (hF _ hlK).2 (hF _ hrK).2 ⟨hlt, htr⟩⟩

/-- The global definition satisfies the plan's affine formula on every
complementary interval, including both endpoints of that interval. -/
theorem fillCocycle_affine_on_gap {K : Set ℝ} {F : ℝ → Cocycle} {a b s t : ℝ}
    (hbound : K ⊆ Icc a b) (hs : s ∈ K) (ht : t ∈ K) (hst : s < t)
    (hgap : Ioo s t ∩ K = ∅) {r : ℝ} (hr : r ∈ Icc s t) :
    fillCocycle K F a b r = affineCocycle s t (F s) (F t) r := by
  have hrab : r ∈ Icc a b := ⟨(hbound hs).1.trans hr.1, hr.2.trans (hbound ht).2⟩
  rcases hr.1.eq_or_lt with he | hsr
  · subst r
    rw [fillCocycle_eq_of_mem hs (hbound hs), affineCocycle_left hst]
  · rcases hr.2.eq_or_lt with he | hrt
    · subst r
      rw [fillCocycle_eq_of_mem ht (hbound ht), affineCocycle_right hst]
    · obtain ⟨hl, hu⟩ := parameterGap_eq_of_gap hs ht hgap ⟨hsr, hrt⟩
      simp only [fillCocycle, min_eq_left hrab.2, max_eq_right hrab.1, hl, hu,
        ite_eq_right hst.ne]

end AhlbergHoffman.A2.PartB.CornerFlux
