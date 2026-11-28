/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Determinants
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting

/-!
# Affine orientation of triples of extreme slopes
-/

@[expose] public section

open Set
open AhlbergHoffman.A2.PartA

namespace AhlbergHoffman.A2.Prescribed

/-- The signed doubled area of a triple of normal vectors. -/
noncomputable def quadArea (a b c : Plane →L[ℝ] ℝ) : ℝ :=
  complexDet (slopeNormal a) (slopeNormal b) +
    complexDet (slopeNormal b) (slopeNormal c) +
    complexDet (slopeNormal c) (slopeNormal a)

lemma quadArea_rotate (a b c : Plane →L[ℝ] ℝ) : quadArea b c a = quadArea a b c := by
  unfold quadArea
  ring

lemma quadArea_swap (a b c : Plane →L[ℝ] ℝ) : quadArea a c b = -quadArea a b c := by
  simp only [quadArea, complexDet]
  ring

lemma quadArea_pos_of_two_dets {μ : PlaneNorm} {a b c : Plane →L[ℝ] ℝ}
    (ha : a ∈ extremeSlopes μ) (hb : b ∈ extremeSlopes μ) (hc : c ∈ extremeSlopes μ)
    (hab : a ≠ b)
    (hAB : 0 < complexDet (slopeNormal a) (slopeNormal b))
    (hBC : 0 < complexDet (slopeNormal b) (slopeNormal c)) : 0 < quadArea a b c := by
  obtain ⟨p, hpμ, hbp, -⟩ := isSupporting_of_mem_extremeSlopes μ b hb
  have hap : a p ≤ 1 := ha.1 p |>.trans hpμ.le
  have hcp : c p ≤ 1 := hc.1 p |>.trans hpμ.le
  have hidentity : quadArea a b c * b p =
      complexDet (slopeNormal b) (slopeNormal c) * (b p - a p) +
      complexDet (slopeNormal a) (slopeNormal b) * (b p - c p) := by
    simp only [quadArea, functional_apply_eq_slopeNormal, complexDet]
    ring
  rw [hbp, mul_one] at hidentity
  have hnonneg : 0 ≤ quadArea a b c := by
    rw [hidentity]
    exact add_nonneg (mul_nonneg hBC.le (by linarith))
      (mul_nonneg hAB.le (by linarith))
  apply lt_of_le_of_ne hnonneg
  intro hzero
  let A := complexDet (slopeNormal a) (slopeNormal b)
  let B := complexDet (slopeNormal b) (slopeNormal c)
  have hsum : 0 < A + B := add_pos hAB hBC
  have harea : complexDet (slopeNormal c) (slopeNormal a) = -(A + B) := by
    change 0 = A + B + complexDet (slopeNormal c) (slopeNormal a) at hzero
    linarith
  have hseg : b ∈ openSegment ℝ a c := by
    refine ⟨B / (A + B), A / (A + B), div_pos hBC hsum, div_pos hAB hsum, ?_, ?_⟩
    · exact (add_div _ _ _).symm.trans (by rw [add_comm B A, div_self hsum.ne'])
    · apply slopeNormal_injective
      apply Complex.ext
      · simp only [slopeNormal, add_apply, smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (div_eq_iff hsum.ne').mpr
        dsimp only [A, B, complexDet, slopeNormal] at harea ⊢
        linear_combination -b (toPlane (1, 0)) * harea
      · simp only [slopeNormal, add_apply, smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (div_eq_iff hsum.ne').mpr
        dsimp only [A, B, complexDet, slopeNormal] at harea ⊢
        linear_combination -b (toPlane (0, 1)) * harea
  exact hab ((mem_extremePoints.mp hb).2 a ha.1 c hc.1 hseg).1

lemma quadArea_pos_of_slopeCCW {μ : PlaneNorm} {a b c : Plane →L[ℝ] ℝ}
    (ha : a ∈ extremeSlopes μ) (hb : b ∈ extremeSlopes μ) (hc : c ∈ extremeSlopes μ)
    (ho : SlopeCCW a b c) : 0 < quadArea a b c := by
  have hpos (r : Plane →L[ℝ] ℝ) (hr : r ∈ extremeSlopes μ) : 0 < ‖slopeNormal r‖ :=
    norm_pos_iff.mpr (slopeNormal_ne_zero_of_supporting
      (isSupporting_of_mem_extremeSlopes μ r hr))
  have hn (r : Plane →L[ℝ] ℝ) (hr : r ∈ extremeSlopes μ) :
      ‖‖slopeNormal r‖⁻¹ • slopeNormal r‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos r hr).ne']
  have horder : ArgCCW (‖slopeNormal a‖⁻¹ • slopeNormal a)
      (‖slopeNormal b‖⁻¹ • slopeNormal b) (‖slopeNormal c‖⁻¹ • slopeNormal c) :=
    (argCCW_pos_smul_iff (inv_pos.mpr (hpos a ha)) (inv_pos.mpr (hpos b hb))
      (inv_pos.mpr (hpos c hc))).mpr ho
  have hdet {r s : Plane →L[ℝ] ℝ}
      (h : 0 < complexDet (‖slopeNormal r‖⁻¹ • slopeNormal r)
        (‖slopeNormal s‖⁻¹ • slopeNormal s)) :
      0 < complexDet (slopeNormal r) (slopeNormal s) := by
    rw [complexDet_smul] at h
    exact pos_of_mul_pos_right h (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _)))
  obtain ⟨hab, hbc, hac⟩ := slopeCCW_pairwise_ne ho
  rcases argCCW_two_pos_dets (hn a ha) (hn b hb) (hn c hc) horder with h | h | h
  · exact quadArea_pos_of_two_dets ha hb hc hab (hdet h.1) (hdet h.2)
  · rw [← quadArea_rotate a b c]
    exact quadArea_pos_of_two_dets hb hc ha hbc (hdet h.1) (hdet h.2)
  · rw [← quadArea_rotate a b c, ← quadArea_rotate b c a]
    exact quadArea_pos_of_two_dets hc ha hb hac.symm (hdet h.1) (hdet h.2)

end AhlbergHoffman.A2.Prescribed
