/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Sector
public import AhlbergHoffman.Infra.Planar.Square
/-!
# Angles along the boundary of a square, in a rotated frame

For a nonzero multiplier `w` (the rotation `A`), the angle `arg (w * z)` of a boundary point
`z = sqPt r s` is `sqAng r s + arg w` up to a multiple of `2π`.
-/
@[expose] public section
open Complex Real
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.Planar

theorem sqAng_anti {r : ℤ} (hr : 0 < r) {s t : ℤ} (h : s < t) : sqAng r t < sqAng r s :=
  strictAnti_int_of_succ_lt (sqAng_succ_lt hr) h

theorem sqAng_add_period_int {r : ℤ} (hr : 0 < r) (s j : ℤ) :
    sqAng r (s + 8 * r * j) = sqAng r s - 2 * π * j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := sqAng_add_period hr (s + 8 * r * i)
    rw [show s + 8 * r * ((i : ℤ) + 1 : ℤ) = s + 8 * r * i + 8 * r by ring, this, ih]
    push_cast; ring
  | pred i ih =>
    have := sqAng_add_period hr (s + 8 * r * (-(i : ℤ) - 1))
    rw [show s + 8 * r * (-(i : ℤ) - 1) + 8 * r = s + 8 * r * (-(i : ℤ)) by ring, ih] at this
    push_cast at this ⊢
    linarith

theorem sqPt_add_period_int {r : ℤ} (s j : ℤ) :
    sqPt r (s + 8 * r * j) = sqPt r s := by
  rw [sqPt, sqPt, Int.add_mul_emod_self_left]

theorem cc_ne_zero_of_closedBox {r : ℤ} (hr : 0 < r) {z : ℤ × ℤ} (hz : ¬ InBox r z) :
    cc z ≠ 0 := by
  intro h
  apply hz
  have h1 : (z.1 : ℝ) = 0 := by simpa [cc] using congrArg Complex.re h
  have h2 : (z.2 : ℝ) = 0 := by simpa [cc] using congrArg Complex.im h
  have h1' : z.1 = 0 := by exact_mod_cast h1
  have h2' : z.2 = 0 := by exact_mod_cast h2
  unfold InBox; rw [h1', h2']; omega

theorem arg_cc_sqPt {r : ℤ} (hr : 0 < r) (s : ℤ) : ∃ m : ℤ, (cc (sqPt r s)).arg = sqAng r s + 2 * π * m := by
  have h := latticeAngle_sqPt hr s
  unfold latticeAngle at h
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  exact ⟨m, by simp only [cc]; linarith⟩

/-- The angle in the rotated frame of a boundary point. -/
theorem psi_sqPt {r : ℤ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℤ) :
    ∃ k : ℤ, (w * cc (sqPt r s)).arg = sqAng r s + w.arg + 2 * π * k := by
  obtain ⟨m, hm⟩ := arg_cc_sqPt hr s
  obtain ⟨k, hk⟩ := arg_mul_shift hw (cc_ne_zero_of_closedBox hr (sqPt_mem hr s).2)
  exact ⟨m + k, by rw [hk, hm]; push_cast; ring⟩

/-- A boundary point has a position whose lifted angle is its angle in the rotated frame. -/
theorem exists_param_psi {r : ℤ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) {z : ℤ × ℤ}
    (hz : InClosedBox r z) (hz' : ¬ InBox r z) :
    ∃ s : ℤ, sqPt r s = z ∧ sqAng r s + w.arg = (w * cc z).arg := by
  obtain ⟨L, -, -, hL⟩ := exists_sqPt_eq hr 0 hz hz'
  obtain ⟨k, hk⟩ := psi_sqPt hr hw (0 + L)
  refine ⟨0 + L + 8 * r * (-k), ?_, ?_⟩
  · rw [sqPt_add_period_int, hL]
  · rw [sqAng_add_period_int hr, ← hL, hk]; push_cast; ring

/-- A boundary point has a position whose lifted angle lies in any half-open window of length
`2π`. -/
theorem exists_param_near {r : ℤ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) {z : ℤ × ℤ}
    (hz : InClosedBox r z) (hz' : ¬ InBox r z) (X : ℝ) :
    ∃ s : ℤ, sqPt r s = z ∧ X - 2 * π < sqAng r s + w.arg ∧ sqAng r s + w.arg ≤ X := by
  obtain ⟨s₀, hs₀, -⟩ := exists_param_psi hr hw hz hz'
  have hp := Real.pi_pos
  set j : ℤ := ⌈(sqAng r s₀ + w.arg - X) / (2 * π)⌉ with hj
  have h1 := Int.le_ceil ((sqAng r s₀ + w.arg - X) / (2 * π))
  have h2 := Int.ceil_lt_add_one ((sqAng r s₀ + w.arg - X) / (2 * π))
  rw [← hj] at h1 h2
  rw [div_le_iff₀ (by positivity)] at h1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h2
  refine ⟨s₀ + 8 * r * j, by rw [sqPt_add_period_int, hs₀], ?_, ?_⟩
  · rw [sqAng_add_period_int hr]; nlinarith
  · rw [sqAng_add_period_int hr]; nlinarith

end AhlbergHoffman.A2.PartB.Late
