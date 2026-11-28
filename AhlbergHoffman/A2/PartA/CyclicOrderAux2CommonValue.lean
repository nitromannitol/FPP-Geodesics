/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2FrameNormals
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Canonical

/-!
# Three canonical families directed along the same unit vector
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem argCCW_two_pos_dets_of_ne_zero {a b c : ℂ} (ho : ArgCCW a b c) :
    (0 < complexDet a b ∧ 0 < complexDet b c) ∨
      (0 < complexDet b c ∧ 0 < complexDet c a) ∨
      (0 < complexDet c a ∧ 0 < complexDet a b) := by
  have hpos {z : ℂ} (hz : z ≠ 0) : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos hz).ne']
  have hrot := (argCCW_pos_smul_iff (inv_pos.mpr (hpos ho.1))
    (inv_pos.mpr (hpos ho.2.1)) (inv_pos.mpr (hpos ho.2.2.1))).mpr ho
  have hdet {x y : ℂ} (h : 0 < complexDet (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)) :
      0 < complexDet x y := by
    rw [complexDet_smul] at h
    exact pos_of_mul_pos_right h (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _)))
  rcases argCCW_two_pos_dets (hn ho.1) (hn ho.2.1) (hn ho.2.2.1) hrot with h | h | h
  · exact Or.inl ⟨hdet h.1, hdet h.2⟩
  · exact Or.inr (Or.inl ⟨hdet h.1, hdet h.2⟩)
  · exact Or.inr (Or.inr ⟨hdet h.1, hdet h.2⟩)

theorem cyc_transverse_of_slopeCCW_of_common_value (F : Frame)
    (hF : complexDet (planeToComplex F.e₁) (planeToComplex F.e₂) = 1)
    {r s t : Plane →L[ℝ] ℝ} {p : Plane} {m : ℝ}
    (hp : 0 < frameCoordinates F p 0) (hm : 0 < m)
    (hrp : r p = m) (hsp : s p = m) (htp : t p = m) (ho : SlopeCCW r s t) :
    Planar.Cyc (r (toPlane (F.R.symm (0, 1))))
      (s (toPlane (F.R.symm (0, 1)))) (t (toPlane (F.R.symm (0, 1)))) := by
  have hRS := normal_det_pos_iff_transverse_lt F hF hp hm hrp hsp
  have hST := normal_det_pos_iff_transverse_lt F hF hp hm hsp htp
  have hTR := normal_det_pos_iff_transverse_lt F hF hp hm htp hrp
  rcases argCCW_two_pos_dets_of_ne_zero ho with h | h | h
  · exact Or.inl ⟨hRS.mp h.1, hST.mp h.2⟩
  · exact Or.inr (Or.inl ⟨hST.mp h.1, hTR.mp h.2⟩)
  · exact Or.inr (Or.inr ⟨hTR.mp h.1, hRS.mp h.2⟩)

theorem ae_endsCCW_of_singleton_dirs (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H K : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s t : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s)
    (hK : IsCanonicalFamily P K t) {μ : PlaneNorm} {p : Plane}
    (hpr : p ∈ contactArc μ r) (hps : p ∈ contactArc μ s) (hpt : p ∈ contactArc μ t)
    (ho : SlopeCCW r s t)
    (hdG : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) = {p})
    (hdH : ∀ᵐ ω ∂P, ∀ x, dir (H ω x) = {p})
    (hdK : ∀ᵐ ω ∂P, ∀ x, dir (K ω x) = {p}) :
    ∀ᵐ ω ∂P, ∀ x, EndsCCW (G ω x) (H ω x) (K ω x) := by
  have hpne : p ≠ 0 := by
    intro he
    have h := hpr.1
    rw [he, norm_zero] at h
    norm_num at h
  obtain ⟨n, -, hpn⟩ := exists_frameTurn_pos hpne
  have hm : 0 < μ.1 p := Convex.pos_of_ne_zero μ.2 hpne
  have hc := cyc_transverse_of_slopeCCW_of_common_value (frameTurn n)
    (frameTurn_determinant n) hpn hm hpr.2.symm hps.2.symm hpt.2.symm ho
  filter_upwards [ae_endsCCW_canonical_of_cyc_transverse_order P hP (frameTurn n) hG hH hK hc
    (ae_forward_frame_of_singleton_dir P hP (frameTurn n) hG hpn hdG)
    (ae_forward_frame_of_singleton_dir P hP (frameTurn n) hH hpn hdH)
    (ae_forward_frame_of_singleton_dir P hP (frameTurn n) hK hpn hdK)] with ω hω x
  exact (endsCCW_frameTurn_iff n).mp (hω x)

end AhlbergHoffman.A2.PartA
