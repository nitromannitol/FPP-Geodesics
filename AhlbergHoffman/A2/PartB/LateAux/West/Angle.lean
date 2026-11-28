/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.ArgCCW
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The counterclockwise order of three directions is rotation invariant

`ArgCCW` is preserved by multiplying the three points by a common unit complex number (and by
positive real scalings of each point separately), and a cone-configuration lemma: when the first point
is within `η` of the closed lower quadrant, the third within `η` of the closed upper quadrant, and the
second in the closed west cone, strict counterclockwise order forces `arg z₃ < arg z₁` (both then
lie within `η` of the positive real axis).
-/

@[expose] public section

open Complex Real

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.A2

/-- One cyclic disjunct is preserved by a common shift of arguments modulo `2π`. -/
theorem cyc_shift_one {a b c a' b' c' θ : ℝ} {ka kb kc : ℤ}
    (ha : -π < a ∧ a ≤ π) (hb : -π < b ∧ b ≤ π) (hc : -π < c ∧ c ≤ π)
    (ha' : -π < a' ∧ a' ≤ π) (hb' : -π < b' ∧ b' ≤ π) (hc' : -π < c' ∧ c' ≤ π)
    (ea : a' = a + θ + 2 * π * ka) (eb : b' = b + θ + 2 * π * kb)
    (ec : c' = c + θ + 2 * π * kc) (hab : a < b) (hbc : b < c) :
    (a' < b' ∧ b' < c') ∨ (b' < c' ∧ c' < a') ∨ (c' < a' ∧ a' < b') := by
  have hp := Real.pi_pos
  have key : ∀ {x y x' y' : ℝ} {kx ky : ℤ}, (-π < x ∧ x ≤ π) → (-π < y ∧ y ≤ π) →
      (-π < x' ∧ x' ≤ π) → (-π < y' ∧ y' ≤ π) → x < y →
      x' - y' = x - y + 2 * π * ((kx : ℝ) - ky) → kx - ky = 0 ∨ kx - ky = 1 := by
    intro x y x' y' kx ky hx hy hx' hy' hxy e
    have l1 : 0 ≤ kx - ky := by
      by_contra hneg
      have : ((kx - ky : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : kx - ky ≤ -1)
      push_cast at this
      linarith only [hx'.1, hy'.2, hxy, e, mul_le_mul_of_nonneg_left this hp.le]
    have l2 : kx - ky ≤ 1 := by
      by_contra hpos
      have : (2 : ℝ) ≤ ((kx - ky : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ kx - ky)
      push_cast at this
      linarith only [hx.1, hy.2, hx'.2, hy'.1, e, mul_le_mul_of_nonneg_left this hp.le]
    omega
  have i1 := key (kx := ka) (ky := kb) ha hb ha' hb' hab (by rw [ea, eb]; ring)
  have i2 := key (kx := kb) (ky := kc) hb hc hb' hc' hbc (by rw [eb, ec]; ring)
  have i3 := key (kx := ka) (ky := kc) ha hc ha' hc' (hab.trans hbc) (by rw [ea, ec]; ring)
  have e1 : (a' - b') = a - b + 2 * π * ((ka : ℝ) - kb) := by rw [ea, eb]; ring
  have e2 : (b' - c') = b - c + 2 * π * ((kb : ℝ) - kc) := by rw [eb, ec]; ring
  rcases i1 with i1 | i1 <;> rcases i2 with i2 | i2
  · have r1 : ((ka : ℝ) - kb) = 0 := by exact_mod_cast i1
    have r2 : ((kb : ℝ) - kc) = 0 := by exact_mod_cast i2
    have p1 : π * ((ka : ℝ) - kb) = π * 0 := by rw [r1]
    have p2 : π * ((kb : ℝ) - kc) = π * 0 := by rw [r2]
    left
    exact ⟨by linarith only [ea, eb, hab, p1], by linarith only [eb, ec, hbc, p2]⟩
  · have r1 : ((ka : ℝ) - kb) = 0 := by exact_mod_cast i1
    have r2 : ((kb : ℝ) - kc) = 1 := by exact_mod_cast i2
    have p1 : π * ((ka : ℝ) - kb) = π * 0 := by rw [r1]
    have p2 : π * ((kb : ℝ) - kc) = π * 1 := by rw [r2]
    right; right
    exact ⟨by linarith only [ea, ec, ha.1, hc.2, p1, p2], by linarith only [ea, eb, hab, p1]⟩
  · have r1 : ((ka : ℝ) - kb) = 1 := by exact_mod_cast i1
    have r2 : ((kb : ℝ) - kc) = 0 := by exact_mod_cast i2
    have p1 : π * ((ka : ℝ) - kb) = π * 1 := by rw [r1]
    have p2 : π * ((kb : ℝ) - kc) = π * 0 := by rw [r2]
    right; left
    exact ⟨by linarith only [eb, ec, hbc, p2], by linarith only [ea, ec, ha.1, hc.2, p1, p2]⟩
  · omega

theorem arg_mul_shift {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    ∃ k : ℤ, (w * z).arg = z.arg + w.arg + 2 * π * k := by
  have h := Complex.arg_mul_coe_angle hw hz
  have h' : ((w * z).arg : Real.Angle) = ((z.arg + w.arg : ℝ) : Real.Angle) := by
    rw [h, Real.Angle.coe_add, add_comm]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h'
  exact ⟨k, by linarith⟩

/-- Strict counterclockwise order is invariant under a common rotation and independent positive
rescalings. -/
theorem ArgCCW.rot_scale {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) {w : ℂ} (hw : w ≠ 0)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃) :
    ArgCCW ((r₁ : ℂ) * (w * z₁)) ((r₂ : ℂ) * (w * z₂)) ((r₃ : ℂ) * (w * z₃)) := by
  obtain ⟨n1, n2, n3, hc⟩ := h
  have hne : ∀ {r : ℝ} {z : ℂ}, 0 < r → z ≠ 0 → (r : ℂ) * (w * z) ≠ 0 := fun hr hz =>
    mul_ne_zero (by exact_mod_cast hr.ne') (mul_ne_zero hw hz)
  refine ⟨hne h₁ n1, hne h₂ n2, hne h₃ n3, ?_⟩
  rw [Complex.arg_real_mul _ h₁, Complex.arg_real_mul _ h₂, Complex.arg_real_mul _ h₃]
  obtain ⟨k1, e1⟩ := arg_mul_shift hw n1
  obtain ⟨k2, e2⟩ := arg_mul_shift hw n2
  obtain ⟨k3, e3⟩ := arg_mul_shift hw n3
  have b : ∀ z : ℂ, -π < z.arg ∧ z.arg ≤ π := fun z => ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  rcases hc with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩
  · exact cyc_shift_one (b z₁) (b z₂) (b z₃) (b _) (b _) (b _) e1 e2 e3 a c
  · have := cyc_shift_one (b z₂) (b z₃) (b z₁) (b _) (b _) (b _) e2 e3 e1 a c
    tauto
  · have := cyc_shift_one (b z₃) (b z₁) (b z₂) (b _) (b _) (b _) e3 e1 e2 a c
    tauto

/-- The cone configuration: `z₁` near the lower quadrant, `z₃` near the upper quadrant, `z₂` in the
closed west cone, strict counterclockwise order forces `arg z₃ < arg z₁`. -/
theorem arg_lt_of_cone {z₁ z₂ z₃ : ℂ} {η : ℝ} (hη : η < π / 6) (h : ArgCCW z₁ z₂ z₃)
    (h1 : -(π / 2) - η < z₁.arg ∧ z₁.arg < η) (h3 : -η < z₃.arg ∧ z₃.arg < π / 2 + η)
    (h2 : 2 * π / 3 ≤ |z₂.arg|) : z₃.arg < z₁.arg := by
  obtain ⟨-, -, -, hc⟩ := h
  have hp := Real.pi_pos
  rcases le_abs'.mp h2 with h2 | h2 <;> rcases hc with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;>
    linarith

end AhlbergHoffman.A2.PartB.Late
