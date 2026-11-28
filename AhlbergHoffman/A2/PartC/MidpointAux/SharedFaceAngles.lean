/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceEndOrder

/-! # Positive combinations lie strictly between their directions -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem argCCW_positive_combination {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (horder : ArgCCW b (-a) a) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ArgCCW a (s • a + t • b) b := by
  have har : a.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hbr : b.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have hna : (-a).arg ≤ -(Real.pi / 2) ∨ Real.pi / 2 ≤ (-a).arg := by
    by_contra h
    push Not at h
    have hh : |(-a).arg| < Real.pi / 2 := abs_lt.mpr ⟨h.1, h.2⟩
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hh with hpos | hzero
    · simp only [Complex.neg_re] at hpos
      linarith only [ha, hpos]
    · have h := congrArg Complex.re hzero
      simp only [Complex.neg_re, Complex.zero_re] at h
      linarith only [ha, h]
  have harg : a.arg < b.arg := by
    rcases horder.2.2.2 with h | h | h
    · rcases hna with hn | hn
      · linarith only [h.1, hbr.1, hn]
      · linarith only [h.2, har.2, hn]
    · exact h.2
    · exact h.1
  have hratio : a.im / a.re < b.im / b.re := by
    simpa only [Complex.tan_arg] using (Real.strictMonoOn_tan.lt_iff_lt har hbr).mpr harg
  have hcross : a.im * b.re < b.im * a.re := (div_lt_div_iff₀ ha hb).mp hratio
  have hc : 0 < (s • a + t • b).re := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact add_pos (mul_pos hs ha) (mul_pos ht hb)
  apply argCCW_of_positive_re_order ha hc hb
  · apply (div_lt_div_iff₀ ha hc).mpr
    have hh := mul_lt_mul_of_pos_left hcross ht
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    nlinarith only [hh]
  · apply (div_lt_div_iff₀ hc hb).mpr
    have hh := mul_lt_mul_of_pos_left hcross hs
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    nlinarith only [hh]

theorem argCCW_normalized_positive_combination {r : Plane →L[ℝ] ℝ} {a b : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hra : 0 < r a) (hrb : 0 < r b)
    (horder : ArgCCW (InnerCone.complexOfPlane b) (-InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane a)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ArgCCW (InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane (‖s • a + t • b‖⁻¹ • (s • a + t • b)))
      (InnerCone.complexOfPlane b) := by
  let k : ℂ := ⟨r (toPlane (1, 0)), -r (toPlane (0, 1))⟩
  have hre (x : Plane) : (k * InnerCone.complexOfPlane x).re = r x := by
    have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    conv_rhs => rw [hx]
    simp only [k, InnerCone.complexOfPlane_apply, Complex.mul_re,
      map_add, map_smul, smul_eq_mul]
    ring
  have hk : k ≠ 0 := by intro h; have hh := hre a; simp only [h, zero_mul, Complex.zero_re] at hh; linarith
  have ha0 : a ≠ 0 := by intro h; simp only [h, map_zero, lt_self_iff_false] at hra
  have hb0 : b ≠ 0 := by intro h; simp only [h, map_zero, lt_self_iff_false] at hrb
  have hza := OuterConeArcs.complexOfPlane_ne_zero ha0
  have hzb := OuterConeArcs.complexOfPlane_ne_zero hb0
  have horder' := (argCCW_mul_left hk hzb (neg_ne_zero.mpr hza) hza).mpr horder
  rw [mul_neg] at horder'
  have hbetween := argCCW_positive_combination
    (a := k * InnerCone.complexOfPlane a) (b := k * InnerCone.complexOfPlane b)
    (by rw [hre]; exact hra) (by rw [hre]; exact hrb) horder' hs ht
  have hd : s • a + t • b ≠ 0 := by
    intro h
    have hh : 0 < r (s • a + t • b) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_pos (mul_pos hs hra) (mul_pos ht hrb)
    simp only [h, map_zero, lt_self_iff_false] at hh
  have hzd := OuterConeArcs.complexOfPlane_ne_zero hd
  have hbetween' : ArgCCW (InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane (s • a + t • b)) (InnerCone.complexOfPlane b) := by
    apply (argCCW_mul_left hk hza hzd hzb).mp
    simpa only [map_add, map_smul, mul_add, mul_smul_comm] using hbetween
  have hnorm := (OuterConeArcs.argCCW_normalize_iff
    (a := a) (b := s • a + t • b) (c := b) ha0 hd hb0).mpr hbetween'
  simpa only [OuterConeArcs.normalize, ha, hb, inv_one, one_smul] using hnorm

theorem argCCW_or_swap_of_positive_support {r : Plane →L[ℝ] ℝ} {a b : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hra : 0 < r a) (hrb : 0 < r b) (hab : a ≠ b) :
    ArgCCW (InnerCone.complexOfPlane b) (-InnerCone.complexOfPlane a)
        (InnerCone.complexOfPlane a) ∨
      ArgCCW (InnerCone.complexOfPlane a) (-InnerCone.complexOfPlane b)
        (InnerCone.complexOfPlane b) := by
  let k : ℂ := ⟨r (toPlane (1, 0)), -r (toPlane (0, 1))⟩
  have hre (x : Plane) : (k * InnerCone.complexOfPlane x).re = r x := by
    have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    conv_rhs => rw [hx]
    simp only [k, InnerCone.complexOfPlane_apply, Complex.mul_re,
      map_add, map_smul, smul_eq_mul]
    ring
  let za := k * InnerCone.complexOfPlane a
  let zb := k * InnerCone.complexOfPlane b
  have haRe : 0 < za.re := by dsimp only [za]; rw [hre]; exact hra
  have hbRe : 0 < zb.re := by dsimp only [zb]; rw [hre]; exact hrb
  have hk : k ≠ 0 := by intro h; have hh := hre a; simp only [h, zero_mul, Complex.zero_re] at hh; linarith
  have ha0 : a ≠ 0 := by intro h; simp only [h, map_zero, lt_self_iff_false] at hra
  have hb0 : b ≠ 0 := by intro h; simp only [h, map_zero, lt_self_iff_false] at hrb
  have hza := OuterConeArcs.complexOfPlane_ne_zero ha0
  have hzb := OuterConeArcs.complexOfPlane_ne_zero hb0
  have hne : za.im / za.re ≠ zb.im / zb.re := by
    intro heq
    have harg : za.arg = zb.arg := Real.strictMonoOn_tan.injOn
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl haRe)))
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hbRe)))
      (by simpa only [Complex.tan_arg] using heq)
    have hnorm : ‖za‖ = ‖zb‖ := by
      simp only [za, zb, norm_mul, InnerCone.complexOfPlane.norm_map, ha, hb]
    have he : za = zb := Complex.ext_norm_arg hnorm harg
    exact hab (InnerCone.complexOfPlane.injective (mul_left_cancel₀ hk he))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    apply (argCCW_mul_left hk hzb (neg_ne_zero.mpr hza) hza).mp
    simpa only [mul_neg] using argCCW_positive_re_antipode haRe haRe hbRe le_rfl hlt
  · right
    apply (argCCW_mul_left hk hza (neg_ne_zero.mpr hzb) hzb).mp
    simpa only [mul_neg] using argCCW_positive_re_antipode hbRe hbRe haRe le_rfl hgt

end AhlbergHoffman.A2.PartC
