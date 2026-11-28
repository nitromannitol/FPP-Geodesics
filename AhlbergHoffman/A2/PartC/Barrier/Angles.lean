/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Circular order on a line in an open half-plane -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

private noncomputable def circleOfComplex (z : ℂ) : Circle := Circle.exp z.arg

private theorem arg_circleOfComplex (z : ℂ) : (circleOfComplex z : ℂ).arg = z.arg :=
  Circle.arg_exp (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)

private theorem circleOfComplex_mul {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    circleOfComplex (c * z) = circleOfComplex c * circleOfComplex z := by
  have h := congrArg (fun a : Real.Angle => AddCircle.homeomorphCircle' a)
    (Complex.arg_mul_coe_angle hc hz)
  rw [← Real.Angle.coe_add] at h
  change Circle.exp (c * z).arg = Circle.exp (c.arg + z.arg) at h
  simpa only [circleOfComplex, Circle.exp_add] using h

private theorem angleDiff_mul_left (c p q : Circle) :
    Circle.angleDiff (c * p) (c * q) = Circle.angleDiff p q := by
  rw [angleDiff_eq_equivIco, angleDiff_eq_equivIco]
  congr 1
  rw [show ((c * q : Circle) : ℂ) = (c : ℂ) * (q : ℂ) from rfl,
    show ((c * p : Circle) : ℂ) = (c : ℂ) * (p : ℂ) from rfl,
    Complex.arg_mul_coe_angle c.coe_ne_zero q.coe_ne_zero,
    Complex.arg_mul_coe_angle c.coe_ne_zero p.coe_ne_zero]
  abel_nf

/-- Multiplying all three directions by a nonzero complex number preserves circular order. -/
theorem argCCW_mul_left_iff {c a b d : ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    ArgCCW (c * a) (c * b) (c * d) ↔ ArgCCW a b d := by
  have hnormalize {a b d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
      ArgCCW a b d ↔ ArgCCW (circleOfComplex a) (circleOfComplex b) (circleOfComplex d) := by
    simp only [ArgCCW, arg_circleOfComplex]
    exact ⟨fun h => ⟨(circleOfComplex a).coe_ne_zero, (circleOfComplex b).coe_ne_zero,
      (circleOfComplex d).coe_ne_zero, h.2.2.2⟩, fun h => ⟨ha, hb, hd, h.2.2.2⟩⟩
  rw [hnormalize (mul_ne_zero hc ha) (mul_ne_zero hc hb) (mul_ne_zero hc hd),
    hnormalize ha hb hd, circleOfComplex_mul hc ha, circleOfComplex_mul hc hb,
    circleOfComplex_mul hc hd, argCCW_iff_angleDiff, argCCW_iff_angleDiff,
    angleDiff_mul_left, angleDiff_mul_left]

private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := by intro he; simp only [he, Complex.zero_re, lt_self_iff_false] at hz
  have hbounds := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Real.arctan_tan hbounds.1 hbounds.2, Real.tan_eq_sin_div_cos,
    Complex.sin_arg, Complex.cos_arg hz0]
  congr 1
  field_simp

private theorem re_one_arg_midpoint {a b : ℂ} (ha : a.re = 1) (hb : b.re = 1)
    (h : ArgCCW a ((1 / 2 : ℝ) • (a + b)) b) : a.arg < b.arg := by
  have hma : ((1 / 2 : ℝ) • (a + b)).re = 1 := by simp [ha, hb]; norm_num
  have hmarg := arg_eq_arctan_of_re_pos (z := (1 / 2 : ℝ) • (a + b)) (by rw [hma]; norm_num)
  have haarg := arg_eq_arctan_of_re_pos (z := a) (by rw [ha]; norm_num)
  have hbarg := arg_eq_arctan_of_re_pos (z := b) (by rw [hb]; norm_num)
  simp only [hma, ha, hb, div_one, Complex.smul_im, Complex.add_im, smul_eq_mul] at hmarg haarg hbarg
  have him : a.im < b.im := by
    by_contra hnot
    have hba : b.im ≤ a.im := le_of_not_gt hnot
    have hlo : b.arg ≤ ((1 / 2 : ℝ) • (a + b)).arg := by
      rw [hbarg, hmarg]
      exact Real.arctan_le_arctan_iff.mpr (by linarith only [hba])
    have hhi : ((1 / 2 : ℝ) • (a + b)).arg ≤ a.arg := by
      rw [haarg, hmarg]
      exact Real.arctan_le_arctan_iff.mpr (by linarith only [hba])
    rcases h.2.2.2 with h | h | h <;> linarith only [h.1, h.2, hlo, hhi]
  rw [haarg, hbarg]
  exact Real.arctan_lt_arctan_iff.mpr him

/-- On the line `Re z = 1`, circular orientation of a strict midpoint selects the short
counterclockwise interval; the negative of its first endpoint is outside that interval. -/
theorem argCCW_neg_of_re_one {a b : ℂ} (ha : a.re = 1) (hb : b.re = 1)
    (h : ArgCCW a ((1 / 2 : ℝ) • (a + b)) b) : ArgCCW b (-a) a := by
  have ha0 : a ≠ 0 := by intro he; simp only [he, Complex.zero_re, zero_ne_one] at ha
  have hb0 : b ≠ 0 := by intro he; simp only [he, Complex.zero_re, zero_ne_one] at hb
  have hab := re_one_arg_midpoint ha hb h
  have habound := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [ha]; norm_num)))
  have hbbound := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hb]; norm_num)))
  refine ⟨hb0, neg_ne_zero.mpr ha0, ha0, ?_⟩
  rcases lt_trichotomy a.im 0 with him | him | him
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    exact Or.inr (Or.inr ⟨hab, by linarith only [habound.1, hbbound.2]⟩)
  · have harg : a.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by rw [ha]; norm_num, him⟩
    have hnegarg : (-a).arg = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨by simp only [Complex.neg_re, ha]; norm_num,
        by simp only [Complex.neg_im, him, neg_zero]⟩
    rw [hnegarg, harg]
    exact Or.inr (Or.inr ⟨by rwa [harg] at hab, by linarith only [hbbound.2, Real.pi_pos]⟩)
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    exact Or.inr (Or.inl ⟨by linarith only [Real.pi_pos], hab⟩)

end AhlbergHoffman.A2.PartC.Barrier
