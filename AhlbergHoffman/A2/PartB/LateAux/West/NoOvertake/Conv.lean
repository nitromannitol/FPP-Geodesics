/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Setup
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Last
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
/-!
# Cones around west and angles in the rotated frame
-/
@[expose] public section
open Filter Set Complex Real
open scoped Topology
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.A2

/-- A point outside the closed cone of slope `τ` around the cut has angle at most `π - arctan τ`
in absolute value. -/
theorem cone_of_abs_arg_gt {ζ : ℂ} {τ : ℝ} (hτ : 0 < τ) (h : π - Real.arctan τ < |ζ.arg|) :
    ζ.re < 0 ∧ |ζ.im| < τ * -ζ.re := by
  have hp := Real.pi_pos
  have he1 : 0 < Real.arctan τ := Real.arctan_pos.mpr hτ
  have he2 : Real.arctan τ < π / 2 := Real.arctan_lt_pi_div_two τ
  set a := ζ.arg with ha
  have haπ : |a| ≤ π := Complex.abs_arg_le_pi ζ
  have hζ : ζ ≠ 0 := by
    intro h0
    rw [h0] at ha
    simp [ha] at h
    linarith
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  set ϑ := π - |a| with hϑ
  have hϑ0 : 0 ≤ ϑ := by linarith
  have hϑe : ϑ < Real.arctan τ := by linarith
  have hcos : Real.cos a = -Real.cos ϑ := by
    rw [hϑ, Real.cos_pi_sub, Real.cos_abs]; ring
  have hsin : |Real.sin a| = Real.sin ϑ := by
    rw [hϑ, Real.sin_pi_sub, Real.abs_sin_eq_sin_abs_of_abs_le_pi haπ]
  have hcϑ : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hre := Complex.norm_mul_cos_arg ζ
  have him := Complex.norm_mul_sin_arg ζ
  have htan : Real.sin ϑ < τ * Real.cos ϑ := by
    have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) he2 hϑe
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_iff₀ hcϑ] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [← hre, ← ha, hcos]; nlinarith
  · have : |ζ.im| = ‖ζ‖ * |Real.sin a| := by
      rw [← him, abs_mul, abs_of_pos hn]
    rw [this, hsin, ← hre, ← ha, hcos]
    nlinarith

theorem abs_arg_gt_of_cone {ζ : ℂ} {τ : ℝ} (hre : ζ.re < 0) (h : |ζ.im| < τ * -ζ.re) :
    π - Real.arctan τ < |ζ.arg| := by
  have hp := Real.pi_pos
  have hτ : 0 < τ := by
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg ζ.im]
  have hζ : ζ ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  set a := ζ.arg with ha
  have haπ : |a| ≤ π := Complex.abs_arg_le_pi ζ
  set ϑ := π - |a| with hϑ
  have hϑ0 : 0 ≤ ϑ := by linarith
  have hcos : Real.cos a = -Real.cos ϑ := by
    rw [hϑ, Real.cos_pi_sub, Real.cos_abs]; ring
  have hsin : |Real.sin a| = Real.sin ϑ := by
    rw [hϑ, Real.sin_pi_sub, Real.abs_sin_eq_sin_abs_of_abs_le_pi haπ]
  have hr := Complex.norm_mul_cos_arg ζ
  have hi := Complex.norm_mul_sin_arg ζ
  have hcϑ : 0 < Real.cos ϑ := by
    rw [← ha] at hr
    rw [hcos] at hr
    nlinarith
  have hϑ2 : ϑ < π / 2 := by
    by_contra hge
    push Not at hge
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [abs_nonneg a])
    linarith
  have hsc : Real.sin ϑ < τ * Real.cos ϑ := by
    have h1 : |ζ.im| = ‖ζ‖ * Real.sin ϑ := by
      rw [← hi, abs_mul, abs_of_pos hn, hsin]
    have h2 : -ζ.re = ‖ζ‖ * Real.cos ϑ := by
      rw [← hr, ← ha, hcos]; ring
    rw [h1, h2] at h
    nlinarith
  have htan : Real.tan ϑ < τ := by
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcϑ]; exact hsc
  have : ϑ < Real.arctan τ := by
    have h1 := Real.arctan_strictMono htan
    rwa [Real.arctan_tan (by linarith) hϑ2] at h1
  linarith

end AhlbergHoffman.A2.PartB.Late
