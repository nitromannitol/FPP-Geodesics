/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCornerAux

/-!
# Gaps of a set containing all endpoints of the dual segments

If `D` consists of supporting functionals, contains every endpoint of every `I_p`, and `(a, b)` is a
gap of `D`, then all supporting functionals strictly between `a` and `b` lie in the interior of
one nondegenerate `I_p`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem exists_corner_of_isGap_aux (μ : PlaneNorm) (D : Set (Plane →L[ℝ] ℝ))
    (hDS : ∀ r ∈ D, IsSupporting μ r)
    (hext : ∀ q : Plane, μ.1 q = 1 → (supportSet μ q).extremePoints ℝ ⊆ D)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap D a b) :
    ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p := by
  obtain ⟨ha, hb, hne, hgap⟩ := hab
  obtain ⟨r0, hr0, hr0ab⟩ := exists_slopeCCW_between (hDS a ha) (hDS b hb) hne
  obtain ⟨p, hp, hr0p, hr0le⟩ := hr0
  have hr0S : r0 ∈ supportSet μ p := ⟨⟨p, hp, hr0p, hr0le⟩, hr0p⟩
  have hnorm := normSq_pos_of_norm_eq_one hp
  -- a point of `I_p` strictly inside the gap is not an endpoint
  have nonext : ∀ s ∈ supportSet μ p, SlopeCCW a s b → s ∉ (supportSet μ p).extremePoints ℝ :=
    fun s _ hsb hs => hgap s (hext p hp hs) hsb
  have hcont := (continuous_gapLam p).continuousOn (s := supportSet μ p)
  obtain ⟨e₁, he₁, hmin⟩ := (isCompact_supportSet μ p).exists_isMinOn ⟨r0, hr0S⟩ hcont
  obtain ⟨e₂, he₂, hmax⟩ := (isCompact_supportSet μ p).exists_isMaxOn ⟨r0, hr0S⟩ hcont
  have hmin' : ∀ s ∈ supportSet μ p, gapLam p e₁ ≤ gapLam p s := fun s hs => hmin hs
  have hmax' : ∀ s ∈ supportSet μ p, gapLam p s ≤ gapLam p e₂ := fun s hs => hmax hs
  have hE₁ := extreme_of_gapLam_min hp he₁ hmin'
  have hE₂ := extreme_of_gapLam_max hp he₂ hmax'
  have hn₁ : ¬ SlopeCCW a e₁ b := hgap e₁ (hext p hp hE₁)
  have hn₂ : ¬ SlopeCCW a e₂ b := hgap e₂ (hext p hp hE₂)
  have hlt₁ : gapLam p e₁ < gapLam p r0 := by
    refine lt_of_le_of_ne (hmin' r0 hr0S) fun h => nonext r0 hr0S hr0ab ?_
    rw [eq_of_gapLam_eq hp he₁.2 hr0p h] at hE₁
    exact hE₁
  have hlt₂ : gapLam p r0 < gapLam p e₂ := by
    refine lt_of_le_of_ne (hmax' r0 hr0S) fun h => nonext r0 hr0S hr0ab ?_
    rw [eq_of_gapLam_eq hp hr0p he₂.2 h]
    exact hE₂
  have hdet : ∀ {s t : Plane →L[ℝ] ℝ}, s p = 1 → t p = 1 → gapLam p s < gapLam p t →
      0 < complexDet (slopeNormal s) (slopeNormal t) := by
    intro s t hs ht hlt
    have := gapLam_det hs ht
    have h2 : 0 < complexDet (slopeNormal s) (slopeNormal t) * (p 0 ^ 2 + p 1 ^ 2) := by
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_right hnorm).mp h2
  have d₁₀ := hdet he₁.2 hr0p hlt₁
  have d₀₂ := hdet hr0p he₂.2 hlt₂
  have d₁₂ := hdet he₁.2 he₂.2 (hlt₁.trans hlt₂)
  have hs₁ : IsSupporting μ e₁ := he₁.1
  have hs₂ : IsSupporting μ e₂ := he₂.1
  have hccw : SlopeCCW e₁ r0 e₂ :=
    slopeCCW_of_two_nonneg_normal_dets hs₁ hr0S.1 hs₂
      (fun h => by rw [h] at hlt₁; exact lt_irrefl _ hlt₁)
      (fun h => by rw [h] at hlt₂; exact lt_irrefl _ hlt₂)
      (fun h => by rw [h] at hlt₁; exact lt_irrefl _ (hlt₁.trans hlt₂))
      d₁₀.le d₀₂.le
  refine ⟨p, hp, ⟨r0, hr0S, e₁, he₁, fun h => ?_⟩, fun r' hr' hr'ab => ?_⟩
  · rw [← h] at hlt₁; exact lt_irrefl _ hlt₁
  have hccw' : SlopeCCW e₁ r' e₂ := slopeCCW_arc hr0ab hr'ab hccw hn₁ hn₂
  have hd : 0 < complexDet (slopeNormal e₁) (slopeNormal r') ∧
      0 < complexDet (slopeNormal r') (slopeNormal e₂) := by
    rcases argCCW_two_pos_dets_of_ne_zero hccw' with h | h | h
    · exact ⟨h.1, h.2⟩
    · have := complexDet_swap (slopeNormal e₁) (slopeNormal e₂)
      have h2 : 0 < complexDet (slopeNormal e₂) (slopeNormal e₁) := h.2
      exact absurd h2 (not_lt.mpr (by linarith))
    · have := complexDet_swap (slopeNormal e₁) (slopeNormal e₂)
      have h2 : 0 < complexDet (slopeNormal e₂) (slopeNormal e₁) := h.1
      exact absurd h2 (not_lt.mpr (by linarith))
  set D0 := complexDet (slopeNormal e₁) (slopeNormal e₂) with hD0
  set α := complexDet (slopeNormal r') (slopeNormal e₂) / D0 with hα
  set β := complexDet (slopeNormal e₁) (slopeNormal r') / D0 with hβ
  have hαpos : 0 < α := div_pos hd.2 d₁₂
  have hβpos : 0 < β := div_pos hd.1 d₁₂
  have hD' : D0 ≠ 0 := d₁₂.ne'
  have key_re : (slopeNormal r').re = α * (slopeNormal e₁).re + β * (slopeNormal e₂).re := by
    have h1 : (slopeNormal r').re * D0 = complexDet (slopeNormal r') (slopeNormal e₂) *
        (slopeNormal e₁).re + complexDet (slopeNormal e₁) (slopeNormal r') *
        (slopeNormal e₂).re := by
      rw [hD0]; unfold complexDet; ring
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
    linarith
  have key_im : (slopeNormal r').im = α * (slopeNormal e₁).im + β * (slopeNormal e₂).im := by
    have h1 : (slopeNormal r').im * D0 = complexDet (slopeNormal r') (slopeNormal e₂) *
        (slopeNormal e₁).im + complexDet (slopeNormal e₁) (slopeNormal r') *
        (slopeNormal e₂).im := by
      rw [hD0]; unfold complexDet; ring
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
    linarith
  have hcomb : r' = α • e₁ + β • e₂ := by
    apply slopeNormal_injective
    rw [slopeNormal_add_smul]
    apply Complex.ext
    · simpa using key_re
    · simpa using key_im
  have hc : 0 < α + β := add_pos hαpos hβpos
  have hmem : (α / (α + β)) • e₁ + (β / (α + β)) • e₂ ∈ supportSet μ p :=
    supportSet_combo hp he₁ he₂ (div_pos hαpos hc).le (div_pos hβpos hc).le (by field_simp)
  have hrs : r' = (α + β) • ((α / (α + β)) • e₁ + (β / (α + β)) • e₂) := by
    rw [hcomb, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne',
      mul_div_cancel₀ _ hc.ne']
  have hr'S : r' ∈ supportSet μ p := by
    have := supporting_eq_of_pos_smul hmem.1 hr' hc hrs
    rw [this]
    exact hmem
  exact ⟨hr'S, nonext r' hr'S hr'ab⟩

end AhlbergHoffman.A2.PartA
