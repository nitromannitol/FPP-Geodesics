/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Frames
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerGeometry

/-!
# Comparing common-contact slopes in a positively oriented coordinate frame
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

open R418

theorem normal_det_in_frame (F : Frame)
    (hF : complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) = 1)
    (r s : Plane →L[ℝ] ℝ) :
    complexDet (slopeNormal r) (slopeNormal s) = r F.e₁ * s F.e₂ - r F.e₂ * s F.e₁ := by
  calc
    _ = complexDet (slopeNormal r) (slopeNormal s) *
        complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) := by rw [hF, mul_one]
    _ = _ := by
      rw [functional_apply_eq_slopeNormal r F.e₁, functional_apply_eq_slopeNormal s F.e₂,
        functional_apply_eq_slopeNormal r F.e₂, functional_apply_eq_slopeNormal s F.e₁]
      dsimp only [complexDet, planeToComplex]
      ring

theorem normal_det_mul_fst_eq (F : Frame)
    (hF : complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) = 1)
    {r s : Plane →L[ℝ] ℝ} {p : Plane} {m : ℝ} (hrp : r p = m) (hsp : s p = m) :
    complexDet (slopeNormal r) (slopeNormal s) * frameCoordinates F p 0 =
      m * (s (toPlane (F.R.symm (0, 1))) - r (toPlane (F.R.symm (0, 1)))) := by
  have hR : inner ℝ F.e₁ p * r F.e₁ + inner ℝ F.e₂ p * r F.e₂ = m :=
    (Convex.frame_apply F.orth r p).symm.trans hrp
  have hS : inner ℝ F.e₁ p * s F.e₁ + inner ℝ F.e₂ p * s F.e₂ = m :=
    (Convex.frame_apply F.orth s p).symm.trans hsp
  rw [normal_det_in_frame F hF, frameCoordinates_fst, frame_transverse_vector]
  linear_combination s F.e₂ * hR - r F.e₂ * hS

theorem normal_det_pos_iff_transverse_lt (F : Frame)
    (hF : complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) = 1)
    {r s : Plane →L[ℝ] ℝ} {p : Plane} {m : ℝ}
    (hp : 0 < frameCoordinates F p 0) (hm : 0 < m) (hrp : r p = m) (hsp : s p = m) :
    0 < complexDet (slopeNormal r) (slopeNormal s) ↔
      r (toPlane (F.R.symm (0, 1))) < s (toPlane (F.R.symm (0, 1))) := by
  have hid := normal_det_mul_fst_eq F hF hrp hsp
  constructor
  · intro hdet
    have hpos : 0 < m * (s (toPlane (F.R.symm (0, 1))) - r (toPlane (F.R.symm (0, 1)))) := by
      rw [← hid]
      exact mul_pos hdet hp
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hm).mp hpos)
  · intro hlt
    have hpos : 0 < complexDet (slopeNormal r) (slopeNormal s) * frameCoordinates F p 0 := by
      rw [hid]
      exact mul_pos hm (sub_pos.mpr hlt)
    exact (mul_pos_iff_of_pos_right hp).mp hpos

theorem normal_det_ne_zero_of_common_value {r s : Plane →L[ℝ] ℝ}
    {p : Plane} {m : ℝ} (hm : 0 < m) (hrp : r p = m) (hsp : s p = m) (hne : r ≠ s) :
    complexDet (slopeNormal r) (slopeNormal s) ≠ 0 := by
  intro hdet
  have hR : (slopeNormal r).re * p 0 + (slopeNormal r).im * p 1 = m :=
    (functional_apply_eq_slopeNormal r p).symm.trans hrp
  have hS : (slopeNormal s).re * p 0 + (slopeNormal s).im * p 1 = m :=
    (functional_apply_eq_slopeNormal s p).symm.trans hsp
  dsimp only [complexDet] at hdet
  have h₀ : m * ((slopeNormal r).re - (slopeNormal s).re) = 0 := by
    linear_combination (slopeNormal s).re * hR - (slopeNormal r).re * hS + p 1 * hdet
  have h₁ : m * ((slopeNormal r).im - (slopeNormal s).im) = 0 := by
    linear_combination (slopeNormal s).im * hR - (slopeNormal r).im * hS - p 0 * hdet
  apply hne
  apply slopeNormal_injective
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hm.ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hm.ne')

theorem slopeCCW_iff_pos_det_of_common_contact_pair {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    {p w : Plane} (hpr : p ∈ contactArc μ r) (hps : p ∈ contactArc μ s)
    (hwt : w ∈ contactArc μ t) (hwp : w ≠ p) :
    SlopeCCW r s t ↔ 0 < complexDet (slopeNormal r) (slopeNormal s) := by
  have hp0 : p ≠ 0 := by intro he; have h := hpr.1; rw [he, norm_zero] at h; norm_num at h
  have hm : 0 < μ.1 p := Convex.pos_of_ne_zero μ.2 hp0
  have hdetne := normal_det_ne_zero_of_common_value hm hpr.2.symm hps.2.symm hrs
  constructor
  · intro ho
    rcases lt_or_gt_of_ne hdetne with hdet | hdet
    · have hsrt := slopeCCW_of_common_contact_pair hs hr ht hrs.symm hrt hst hps hpr hwt hwp
        (by rw [complexDet_swap]; linarith only [hdet])
      exact False.elim (ho.not_swap hsrt.rotate)
    · exact hdet
  · exact slopeCCW_of_common_contact_pair hr hs ht hrs hst hrt hpr hps hwt hwp

end AhlbergHoffman.A2.PartA
