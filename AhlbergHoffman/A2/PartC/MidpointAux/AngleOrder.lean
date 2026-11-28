/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeAngles

/-! # Circular order in a positive linear chart -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

private noncomputable def circleArg (z : ℂ) : Circle := Circle.exp z.arg

private theorem arg_circleArg (z : ℂ) : (circleArg z : ℂ).arg = z.arg := by
  exact Circle.arg_exp (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)

private theorem argCCW_iff_circleArg {z₁ z₂ z₃ : ℂ}
    (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0) :
    ArgCCW z₁ z₂ z₃ ↔
      0 < Circle.angleDiff (circleArg z₁) (circleArg z₂) ∧
        Circle.angleDiff (circleArg z₁) (circleArg z₂) <
          Circle.angleDiff (circleArg z₁) (circleArg z₃) := by
  have hcircle : ArgCCW z₁ z₂ z₃ ↔
      ArgCCW (circleArg z₁) (circleArg z₂) (circleArg z₃) := by
    have hc₁ : (circleArg z₁ : ℂ) ≠ 0 := (circleArg z₁).coe_ne_zero
    have hc₂ : (circleArg z₂ : ℂ) ≠ 0 := (circleArg z₂).coe_ne_zero
    have hc₃ : (circleArg z₃ : ℂ) ≠ 0 := (circleArg z₃).coe_ne_zero
    have ha₁ := arg_circleArg z₁
    have ha₂ := arg_circleArg z₂
    have ha₃ := arg_circleArg z₃
    unfold ArgCCW
    constructor
    · rintro ⟨-, -, -, h⟩
      exact ⟨hc₁, hc₂, hc₃, by simpa [ha₁, ha₂, ha₃] using h⟩
    · rintro ⟨-, -, -, h⟩
      exact ⟨h₁, h₂, h₃, by simpa [ha₁, ha₂, ha₃] using h⟩
  exact hcircle.trans (InnerCone.argCCW_iff_angleDiff)

private theorem angleDiff_mul_left (a b c : Circle) :
    Circle.angleDiff (a * b) (a * c) = Circle.angleDiff b c := by
  apply (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp))
  · exact ⟨Circle.angleDiff_nonneg _ _, by simpa using Circle.angleDiff_lt_two_pi _ _⟩
  · exact ⟨Circle.angleDiff_nonneg _ _, by simpa using Circle.angleDiff_lt_two_pi _ _⟩
  have h₁ : Circle.exp (Circle.angleDiff (a * b) (a * c)) * b = c := by
    have h := Circle.exp_angleDiff_mul (x := a * b) (y := a * c)
    apply mul_left_cancel
    calc
      a * (Circle.exp (Circle.angleDiff (a * b) (a * c)) * b) =
          Circle.exp (Circle.angleDiff (a * b) (a * c)) * (a * b) := by ac_rfl
      _ = a * c := h
  have h₂ : Circle.exp (Circle.angleDiff b c) * b = c :=
    Circle.exp_angleDiff_mul (x := b) (y := c)
  exact mul_right_cancel (h₁.trans h₂.symm)

theorem argCCW_mul_left {z₁ z₂ z₃ k : ℂ} (hk : k ≠ 0)
    (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0) :
    ArgCCW (k * z₁) (k * z₂) (k * z₃) ↔ ArgCCW z₁ z₂ z₃ := by
  have hprod (z : ℂ) (hz : z ≠ 0) : circleArg (k * z) = circleArg k * circleArg z := by
    calc
      circleArg (k * z) = Real.Angle.toCircle ((k * z).arg : Real.Angle) := by rfl
      _ = Real.Angle.toCircle ((k.arg : Real.Angle) + (z.arg : Real.Angle)) := by
        congr 1
        exact Complex.arg_mul_coe_angle hk hz
      _ = Real.Angle.toCircle (k.arg : Real.Angle) * Real.Angle.toCircle (z.arg : Real.Angle) :=
        Real.Angle.toCircle_add _ _
      _ = circleArg k * circleArg z := by rfl
  rw [argCCW_iff_circleArg (mul_ne_zero hk h₁) (mul_ne_zero hk h₂) (mul_ne_zero hk h₃),
    argCCW_iff_circleArg h₁ h₂ h₃]
  rw [hprod z₁ h₁, hprod z₂ h₂, hprod z₃ h₃]
  simp only [angleDiff_mul_left]

theorem argCCW_of_positive_re_order {z₁ z₂ z₃ : ℂ}
    (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) (h₃ : 0 < z₃.re)
    (h₁₂ : z₁.im / z₁.re < z₂.im / z₂.re)
    (h₂₃ : z₂.im / z₂.re < z₃.im / z₃.re) : ArgCCW z₁ z₂ z₃ := by
  have hn₁ : z₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn₂ : z₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn₃ : z₃ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have ha₁ : z₁.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁))
  have ha₂ : z₂.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂))
  have ha₃ : z₃.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₃))
  have harg₁₂ : z₁.arg < z₂.arg := by
    exact (Real.strictMonoOn_tan.lt_iff_lt ha₁ ha₂).mp (by simpa [Complex.tan_arg] using h₁₂)
  have harg₂₃ : z₂.arg < z₃.arg := by
    exact (Real.strictMonoOn_tan.lt_iff_lt ha₂ ha₃).mp (by simpa [Complex.tan_arg] using h₂₃)
  refine ⟨hn₁, hn₂, hn₃, Or.inl ⟨harg₁₂, harg₂₃⟩⟩

/-- A positive half-plane chart also orders a pair of positive normals around the antipode of
its lower endpoint. -/
theorem argCCW_positive_re_antipode {z₀ z₁ z₂ : ℂ}
    (h₀ : 0 < z₀.re) (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re)
    (h₀₁ : z₀.im / z₀.re ≤ z₁.im / z₁.re)
    (h₁₂ : z₁.im / z₁.re < z₂.im / z₂.re) : ArgCCW z₂ (-z₀) z₁ := by
  have hn₀ : z₀ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn₁ : z₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn₂ : z₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have ha₀ : z₀.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₀))
  have ha₁ : z₁.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁))
  have ha₂ : z₂.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂))
  have harg₀₁ : z₀.arg ≤ z₁.arg := by
    by_contra h
    have hlt : z₁.arg < z₀.arg := lt_of_not_ge h
    have htan := (Real.strictMonoOn_tan.lt_iff_lt ha₁ ha₀).mpr hlt
    have hratio : z₁.im / z₁.re < z₀.im / z₀.re := by
      simpa [Complex.tan_arg] using htan
    linarith
  have harg₁₂ : z₁.arg < z₂.arg :=
    (Real.strictMonoOn_tan.lt_iff_lt ha₁ ha₂).mp (by simpa [Complex.tan_arg] using h₁₂)
  refine ⟨hn₂, neg_ne_zero.mpr hn₀, hn₁, ?_⟩
  by_cases hIm : 0 < z₀.im
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hIm]
    right
    left
    constructor
    · have hleft : z₀.arg - Real.pi < -(Real.pi / 2) := by linarith [ha₀.2]
      exact hleft.trans ha₁.1
    · exact harg₁₂
  · have hIm' : z₀.im ≤ 0 := le_of_not_gt hIm
    by_cases hzero : z₀.im = 0
    · have hz : z₀ = (z₀.re : ℂ) := by
        apply Complex.ext <;> simp [hzero]
      rw [hz]
      have hneg : -(z₀.re : ℂ) = ((-z₀.re : ℝ) : ℂ) := by simp
      have hargNeg : (- (z₀.re : ℂ)).arg = Real.pi := by
        rw [hneg]
        exact Complex.arg_ofReal_of_neg (by linarith : -z₀.re < 0)
      rw [hargNeg]
      right
      right
      constructor
      · exact harg₁₂
      · exact lt_trans ha₂.2 (by linarith [Real.pi_pos])
    · have hImNeg : z₀.im < 0 := lt_of_le_of_ne hIm' hzero
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hImNeg]
      right
      right
      constructor
      · exact harg₁₂
      · have hright : Real.pi / 2 < z₀.arg + Real.pi := by linarith [ha₀.1]
        exact (lt_trans ha₂.2 hright)

end AhlbergHoffman.A2.PartC
