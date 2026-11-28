/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Finite real infima inside the EReal infimum

Nonemptiness and a real lower bound are retained explicitly. In particular
the empty real class still has EReal infimum top.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.P10

def realMeanImage (S : Set ℝ) : Set EReal := (fun x : ℝ => (x : EReal)) '' S

theorem ereal_sInf_ne_top {S : Set ℝ} (hS : S.Nonempty) : sInf (realMeanImage S) ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hS
  exact ne_top_of_le_ne_top (EReal.coe_ne_top x) (sInf_le ⟨x, hx, rfl⟩)

theorem ereal_sInf_ne_bot {S : Set ℝ} (hS : BddBelow S) : sInf (realMeanImage S) ≠ ⊥ := by
  obtain ⟨l, hl⟩ := hS
  apply ne_bot_of_le_ne_bot (EReal.coe_ne_bot l)
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hl hx)

theorem ereal_sInf_eq_coe {S : Set ℝ} (hS : S.Nonempty) (hb : BddBelow S) :
    sInf (realMeanImage S) = ((sInf S : ℝ) : EReal) := by
  have htop := ereal_sInf_ne_top hS
  have hbot := ereal_sInf_ne_bot hb
  have he := EReal.coe_toReal htop hbot
  apply le_antisymm
  · rw [← he]
    apply EReal.coe_le_coe_iff.mpr
    apply le_csInf hS
    intro x hx
    apply EReal.coe_le_coe_iff.mp
    rw [he]
    exact sInf_le ⟨x, hx, rfl⟩
  · apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb hx)

theorem finite_real_infimum_of_bounds (S : Set ℝ) (l u : ℝ)
    (hl : (l : EReal) ≤ sInf (realMeanImage S))
    (hu : sInf (realMeanImage S) ≤ (u : EReal)) :
    S.Nonempty ∧ BddBelow S ∧ sInf (realMeanImage S) = ((sInf S : ℝ) : EReal) ∧
      l ≤ sInf S ∧ sInf S ≤ u := by
  have hS : S.Nonempty := by
    by_contra hh
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hh
    simp only [he, realMeanImage, image_empty, sInf_empty] at hu
    exact (EReal.coe_ne_top u) (top_le_iff.mp hu)
  have hb : BddBelow S := by
    refine ⟨l, ?_⟩
    intro x hx
    exact EReal.coe_le_coe_iff.mp (hl.trans (sInf_le ⟨x, hx, rfl⟩))
  have he := ereal_sInf_eq_coe hS hb
  refine ⟨hS, hb, he, ?_, ?_⟩
  · exact EReal.coe_le_coe_iff.mp (he ▸ hl)
  · exact EReal.coe_le_coe_iff.mp (he ▸ hu)

theorem exists_mem_lt_sInf_add {S : Set ℝ} (hS : S.Nonempty) (hb : BddBelow S)
    {t : ℝ} (ht : 0 < t) : ∃ x ∈ S, sInf S ≤ x ∧ x < sInf S+t := by
  obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right _ ht)
  exact ⟨x, hx, csInf_le hb hx, hxt⟩

end AhlbergHoffman.Strict.R415.P10
