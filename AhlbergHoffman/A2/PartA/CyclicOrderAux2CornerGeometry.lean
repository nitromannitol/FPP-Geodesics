/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Convex

/-!
# Supporting normal order for a common contact pair and an exterior contact
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem slopeCCW_of_two_nonneg_normal_dets {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (hRS : 0 ≤ complexDet (slopeNormal r) (slopeNormal s))
    (hST : 0 ≤ complexDet (slopeNormal s) (slopeNormal t)) : SlopeCCW r s t := by
  have hpos (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) : 0 < ‖slopeNormal ρ‖ :=
    norm_pos_iff.mpr (slopeNormal_ne_zero_of_supporting hρ)
  have hnorm (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
      ‖‖slopeNormal ρ‖⁻¹ • slopeNormal ρ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos ρ hρ).ne']
  have harg (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
      (‖slopeNormal ρ‖⁻¹ • slopeNormal ρ).arg = (slopeNormal ρ).arg :=
    Complex.arg_real_mul _ (inv_pos.mpr (hpos ρ hρ))
  have hneq {ρ σ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
      (hne : ρ ≠ σ) : ‖slopeNormal ρ‖⁻¹ • slopeNormal ρ ≠ ‖slopeNormal σ‖⁻¹ • slopeNormal σ := by
    intro he
    have hearg := congrArg Complex.arg he
    rw [harg ρ hρ, harg σ hσ] at hearg
    exact hne (supporting_eq_of_slopeNormal_arg_eq hρ hσ hearg)
  have hdet {a b : ℂ} (ha : 0 ≤ complexDet a b) :
      0 ≤ complexDet (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) := by
    rw [complexDet_smul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _))) ha
  have ho := argCCW_of_two_nonneg_dets (hnorm r hr) (hnorm s hs) (hnorm t ht)
    (hneq hr hs hrs) (hneq hs ht hst) (hneq hr ht hrt) (hdet hRS) (hdet hST)
  exact (argCCW_pos_smul_iff (inv_pos.mpr (hpos r hr)) (inv_pos.mpr (hpos s hs))
    (inv_pos.mpr (hpos t ht))).mp ho

theorem eq_or_neg_of_unit_det_eq_zero {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hdet : complexDet (planeToComplex p) (planeToComplex q) = 0) : q = p ∨ q = -p := by
  have hp1 := Convex.norm_sq_eq p
  have hq1 := Convex.norm_sq_eq q
  rw [hp] at hp1
  rw [hq] at hq1
  dsimp only [complexDet, planeToComplex] at hdet
  have hdot : (p 0 * q 0 + p 1 * q 1) ^ 2 = 1 := by
    linear_combination (-(q 0 ^ 2 + q 1 ^ 2)) * hp1 - hq1 - (p 0 * q 1 - p 1 * q 0) * hdet
  have hdot' : (p 0 * q 0 + p 1 * q 1 - 1) * (p 0 * q 0 + p 1 * q 1 + 1) = 0 := by
    linear_combination hdot
  rcases mul_eq_zero.mp hdot' with h | h
  · left
    apply (Convex.eq_iff q p).mpr
    have hs : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 := by
      linear_combination (-1) * hp1 - hq1 - 2 * h
    have e0 := (pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (by linarith only [hs, sq_nonneg (p 1 - q 1)]) (sq_nonneg (p 0 - q 0)))
    have e1 := (pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (by linarith only [hs, sq_nonneg (p 0 - q 0)]) (sq_nonneg (p 1 - q 1)))
    constructor
    · linarith only [e0]
    · linarith only [e1]
  · right
    apply (Convex.eq_iff q (-p)).mpr
    have hs : (p 0 + q 0) ^ 2 + (p 1 + q 1) ^ 2 = 0 := by
      linear_combination (-1) * hp1 - hq1 + 2 * h
    have e0 := (pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (by linarith only [hs, sq_nonneg (p 1 + q 1)]) (sq_nonneg (p 0 + q 0)))
    have e1 := (pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (by linarith only [hs, sq_nonneg (p 0 + q 0)]) (sq_nonneg (p 1 + q 1)))
    simp only [PiLp.neg_apply]
    constructor
    · linarith only [e0]
    · linarith only [e1]

theorem slopeCCW_of_common_contact_pair {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    {p w : Plane} (hpr : p ∈ contactArc μ r) (hps : p ∈ contactArc μ s)
    (hwt : w ∈ contactArc μ t) (hwp : w ≠ p)
    (hdet : 0 < complexDet (slopeNormal r) (slopeNormal s)) : SlopeCCW r s t := by
  have hRS := hdet.le
  have hrot (hTR : 0 ≤ complexDet (slopeNormal t) (slopeNormal r)) : SlopeCCW r s t :=
    (slopeCCW_of_two_nonneg_normal_dets ht hr hs hrt.symm hrs hst.symm hTR hRS).rotate
  rcases lt_trichotomy 0 (complexDet (planeToComplex p) (planeToComplex w)) with hd | hd | hd
  · exact slopeCCW_of_two_nonneg_normal_dets hr hs ht hrs hst hrt hRS
      (nonneg_of_mul_nonneg_left (contact_det_product_nonneg hs ht hps hwt) hd)
  · have hwp' : w = -p := (eq_or_neg_of_unit_det_eq_zero hpr.1 hwt.1 hd.symm).resolve_left hwp
    have hp0 : p ≠ 0 := by intro he; have h := hpr.1; rw [he, norm_zero] at h; norm_num at h
    have hm : 0 < μ.1 p := Convex.pos_of_ne_zero μ.2 hp0
    have htp : t p < 0 := by
      have h := hwt.2
      rw [hwp', map_neg_eq_map, map_neg] at h
      linarith
    have hrp : (slopeNormal r).re * p 0 + (slopeNormal r).im * p 1 = μ.1 p := by
      rw [← functional_apply_eq_slopeNormal]
      exact hpr.2.symm
    have hsp : (slopeNormal s).re * p 0 + (slopeNormal s).im * p 1 = μ.1 p := by
      rw [← functional_apply_eq_slopeNormal]
      exact hps.2.symm
    have htp' := functional_apply_eq_slopeNormal t p
    have hid : μ.1 p * (complexDet (slopeNormal s) (slopeNormal t) +
        complexDet (slopeNormal t) (slopeNormal r)) =
        -complexDet (slopeNormal r) (slopeNormal s) * t p := by
      dsimp only [complexDet]
      linear_combination
        -((slopeNormal s).re * (slopeNormal t).im - (slopeNormal s).im * (slopeNormal t).re) * hrp -
        ((slopeNormal t).re * (slopeNormal r).im - (slopeNormal t).im * (slopeNormal r).re) * hsp +
        ((slopeNormal r).re * (slopeNormal s).im - (slopeNormal r).im * (slopeNormal s).re) * htp'
    have hsum : 0 < complexDet (slopeNormal s) (slopeNormal t) +
        complexDet (slopeNormal t) (slopeNormal r) := by
      have hmul : 0 < μ.1 p * (complexDet (slopeNormal s) (slopeNormal t) +
          complexDet (slopeNormal t) (slopeNormal r)) := by
        rw [hid]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hdet) htp
      exact (mul_pos_iff_of_pos_left hm).mp hmul
    by_cases hST : 0 ≤ complexDet (slopeNormal s) (slopeNormal t)
    · exact slopeCCW_of_two_nonneg_normal_dets hr hs ht hrs hst hrt hRS hST
    · exact hrot (by linarith)
  · have hwpdet : 0 < complexDet (planeToComplex w) (planeToComplex p) := by
      rw [complexDet_swap]
      linarith only [hd]
    exact hrot (nonneg_of_mul_nonneg_left (contact_det_product_nonneg ht hr hwt hpr) hwpdet)

end AhlbergHoffman.A2.PartA
