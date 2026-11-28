/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# Angles of points in the west and south cones
-/
@[expose] public section
open Complex Real
namespace AhlbergHoffman.A2.PartB.Late

theorem cos_three_pi_div_four : Real.cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- A point of the open west cone has angle of absolute value more than `3π/4`. -/
theorem three_pi_div_four_lt_abs_arg {z : ℂ} (h : z.re + |z.im| < 0) : 3 * π / 4 < |z.arg| := by
  have hp := Real.pi_pos
  have hre : z.re < 0 := by have := abs_nonneg z.im; linarith
  have hz : z ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  by_contra hle
  push Not at hle
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) (by linarith) hle
  rw [Real.cos_abs, Complex.cos_arg hz, cos_three_pi_div_four] at hc
  have hsq : ‖z‖ ^ 2 < 2 * z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : z.im ^ 2 < z.re ^ 2 := by
      have h1 : |z.im| < -z.re := by linarith
      nlinarith [sq_abs z.im, abs_nonneg z.im]
    nlinarith
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : 0 ≤ √2 / 2 := by positivity
  have hneg : -(√2 / 2) ≤ z.re / ‖z‖ := hc
  have hlt : z.re / ‖z‖ < 0 := div_neg_of_neg_of_pos hre hn
  have h4 : (z.re / ‖z‖) ^ 2 ≤ (√2 / 2) ^ 2 := by nlinarith
  rw [div_pow, h2, div_le_iff₀ (by positivity)] at h4
  nlinarith

/-- A nonzero point of the closed south cone has angle in `[-3π/4, -π/4]`. -/
theorem arg_mem_south_cone {z : ℂ} (hz : z ≠ 0) (h : z.im ≤ -|z.re|) :
    -(3 * π / 4) ≤ z.arg ∧ z.arg ≤ -(π / 4) := by
  have hp := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have him : z.im < 0 := by
    by_contra hge
    push Not at hge
    have : z.im = 0 := le_antisymm (by have := abs_nonneg z.re; linarith) hge
    have hre : z.re = 0 := by
      have : |z.re| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    exact hz (Complex.ext hre this)
  have harg : z.arg < 0 := Complex.arg_neg_iff.mpr him
  have hneg : 0 < -z.arg := by linarith
  have hlt : -z.arg < π := by have := Complex.neg_pi_lt_arg z; linarith
  have hcos : Real.cos (-z.arg) = z.re / ‖z‖ := by rw [Real.cos_neg, Complex.cos_arg hz]
  have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : z.re ^ 2 ≤ z.im ^ 2 := by
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have habs : (z.re / ‖z‖) ^ 2 ≤ (√2 / 2) ^ 2 := by
    rw [div_pow, h2, div_le_iff₀ (by positivity)]; nlinarith
  have hb := abs_le_of_sq_le_sq' habs (by positivity)
  constructor
  · by_contra hc
    push Not at hc
    have h3 : 3 * π / 4 < -z.arg := by linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hlt.le h3
    rw [hcos, cos_three_pi_div_four] at this
    linarith [hb.1]
  · by_contra hc
    push Not at hc
    have h3 : -z.arg < π / 4 := by linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h3
    rw [hcos, Real.cos_pi_div_four] at this
    linarith [hb.2]

end AhlbergHoffman.A2.PartB.Late
