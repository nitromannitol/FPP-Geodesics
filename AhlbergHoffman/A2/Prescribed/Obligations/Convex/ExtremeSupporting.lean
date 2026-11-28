/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupportingAux

/-!
# Extreme points of the dual ball are supporting forms
Part II, Section 1.2; Part III, Section 5.1 (extreme points of the dual ball are supporting forms).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Extreme points of the dual ball are supporting forms** (Part II, Section 1.2; Part III, Section 5.1). -/
theorem isSupporting_of_mem_extremeSlopes (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ)
    (hρ : ρ ∈ extremeSlopes μ) : IsSupporting μ ρ := by
  have hρ' : ρ ∈ (dualBall μ).extremePoints ℝ := hρ
  have hle : ∀ q : Plane, ρ q ≤ μ.1 q := (mem_extremePoints.1 hρ').1
  by_contra hns
  have hlt : ∀ q : Plane, q ≠ 0 → ρ q < μ.1 q := by
    intro q hq
    refine lt_of_le_of_ne (hle q) fun heq => hns ?_
    have hpos : 0 < μ.1 q := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hq
    refine ⟨(μ.1 q)⁻¹ • q, ?_, ?_, fun x hx => (hle x).trans hx⟩
    · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, smul_eq_mul, heq, inv_mul_cancel₀ hpos.ne']
  obtain ⟨m, hm, hmx⟩ := extremeSupporting_exists_pos_mul_norm_le_sub μ ρ hlt
  let ℓ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hℓ0 : ℓ (EuclideanSpace.single 0 1) = 1 := by simp [ℓ]
  have hℓ : ℓ ≠ 0 := fun h => by simp [h] at hℓ0
  have hℓn : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  have hεpos : 0 < m / (‖ℓ‖ + 1) := by positivity
  have hεℓ : m / (‖ℓ‖ + 1) * ‖ℓ‖ ≤ m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hbound : ∀ x : Plane, m / (‖ℓ‖ + 1) * |ℓ x| ≤ m * ‖x‖ := by
    intro x
    have h1 : |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs] using ℓ.le_opNorm x
    calc m / (‖ℓ‖ + 1) * |ℓ x| ≤ m / (‖ℓ‖ + 1) * (‖ℓ‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h1 hεpos.le
      _ = (m / (‖ℓ‖ + 1) * ‖ℓ‖) * ‖x‖ := by ring
      _ ≤ m * ‖x‖ := mul_le_mul_of_nonneg_right hεℓ (norm_nonneg x)
  have h1 : ρ + (m / (‖ℓ‖ + 1)) • ℓ ∈ dualBall μ := by
    intro x
    have := hmx x
    have := hbound x
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (ℓ x)) hεpos.le]
  have h2 : ρ - (m / (‖ℓ‖ + 1)) • ℓ ∈ dualBall μ := by
    intro x
    have := hmx x
    have := hbound x
    simp only [sub_apply, smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (ℓ x)) hεpos.le]
  have hseg : ρ ∈ openSegment ℝ (ρ + (m / (‖ℓ‖ + 1)) • ℓ) (ρ - (m / (‖ℓ‖ + 1)) • ℓ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hext := ((mem_extremePoints.1 hρ').2 _ h1 _ h2 hseg).1
  have hsm : (m / (‖ℓ‖ + 1)) • ℓ = 0 := by
    have := congrArg (fun σ => σ - ρ) hext
    simpa using this
  rcases smul_eq_zero.1 hsm with h | h
  · exact hεpos.ne' h
  · exact hℓ h

end AhlbergHoffman.A2.Prescribed
