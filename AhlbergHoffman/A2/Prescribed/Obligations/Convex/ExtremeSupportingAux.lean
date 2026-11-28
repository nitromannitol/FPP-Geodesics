/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Helpers for extreme points of the dual ball

Deterministic ingredient of `isSupporting_of_mem_extremeSlopes`
(Part II, Section 1.2; Part III, Section 5.1): a form that stays strictly below the norm off the
origin stays below it by a definite multiple of the Euclidean norm (compactness of the sphere).
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- If `ρ x < μ x` for all `x ≠ 0`, then `m ‖x‖ ≤ μ x - ρ x` for some `m > 0` and all `x`. -/
theorem extremeSupporting_exists_pos_mul_norm_le_sub (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ)
    (hlt : ∀ q : Plane, q ≠ 0 → ρ q < μ.1 q) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Plane, m * ‖x‖ ≤ μ.1 x - ρ x := by
  have hne : (Metric.sphere (0 : Plane) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcont : Continuous fun x : Plane => μ.1 x - ρ x :=
    (AhlbergHoffman.Convex.continuous_seminorm μ.1).sub ρ.continuous
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn hne
    hcont.continuousOn
  have hx₀1 : ‖x₀‖ = 1 := by simpa using hx₀
  have hx₀ne : x₀ ≠ 0 := by
    rintro rfl
    simp at hx₀1
  have hpos : 0 < μ.1 x₀ - ρ x₀ := sub_pos.2 (hlt x₀ hx₀ne)
  refine ⟨μ.1 x₀ - ρ x₀, hpos, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Plane) 1 := by
    simp [norm_smul, hxn.ne']
  have h := hmin hmem
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at h
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn] at h
  have h2 : (μ.1 x₀ - ρ x₀) * ‖x‖ ≤ ‖x‖ * (‖x‖⁻¹ * (μ.1 x - ρ x)) :=
    by nlinarith [h, hxn]
  calc (μ.1 x₀ - ρ x₀) * ‖x‖ ≤ ‖x‖ * (‖x‖⁻¹ * (μ.1 x - ρ x)) := h2
    _ = μ.1 x - ρ x := by field_simp

end AhlbergHoffman.A2.Prescribed
