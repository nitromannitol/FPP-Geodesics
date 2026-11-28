/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Helpers for `exists_extremeSlope_outside_gap`: `E_*` has at least three points

The dual ball is compact and convex, hence the closed convex hull of `E_*` (Krein-Milman). If `E_*`
were contained in `{a, b}`, the dual ball would lie in the hyperplane `{ρ | ρ x = a x}` for a
nonzero `x` with `a x = b x`, which is impossible since the dual ball is a neighbourhood of `0`.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2 Set

/-- The dual ball is convex. -/
theorem gapOutside_convex_dualBall (μ : PlaneNorm) : Convex ℝ (dualBall μ) := by
  intro ρ hρ σ hσ s t hs ht hst x
  have h1 : ρ x ≤ μ.1 x := hρ x
  have h2 : σ x ≤ μ.1 x := hσ x
  calc (s • ρ + t • σ) x = s * ρ x + t * σ x := by simp
    _ ≤ s * μ.1 x + t * μ.1 x :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)
    _ = μ.1 x := by rw [← add_mul, hst, one_mul]

/-- The dual ball is compact. -/
theorem gapOutside_isCompact_dualBall (μ : PlaneNorm) : IsCompact (dualBall μ) := by
  have hclosed : IsClosed (dualBall μ) := by
    have : dualBall μ = ⋂ x : Plane, {ρ : Plane →L[ℝ] ℝ | ρ x ≤ μ.1 x} := by
      ext ρ
      simp [dualBall]
    rw [this]
    exact isClosed_iInter fun x =>
      isClosed_le ((ContinuousLinearMap.apply ℝ ℝ x).continuous) continuous_const
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane →L[ℝ] ℝ)) (r := C)).subset fun ρ hρ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact AhlbergHoffman.Convex.norm_le_of_le hρ hC0 hC

/-- A scalar multiple of `⟪x, ·⟫` lies in the dual ball when it is small enough. -/
theorem gapOutside_smul_inner_mem_dualBall (μ : PlaneNorm) {c : ℝ} (hcn : 0 ≤ c)
    (hc : ∀ y : Plane, c * ‖y‖ ≤ μ.1 y) {x : Plane} (hx : x ≠ 0) (σ : ℝ) (hσ : |σ| = 1) :
    (σ * (c / ‖x‖)) • innerSL ℝ x ∈ dualBall μ := by
  intro y
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : |(innerSL ℝ x : Plane →L[ℝ] ℝ) y| ≤ ‖x‖ * ‖y‖ := by
    simpa using abs_real_inner_le_norm x y
  calc ((σ * (c / ‖x‖)) • innerSL ℝ x : Plane →L[ℝ] ℝ) y
      = (σ * (c / ‖x‖)) * (innerSL ℝ x : Plane →L[ℝ] ℝ) y := by simp
    _ ≤ |(σ * (c / ‖x‖)) * (innerSL ℝ x : Plane →L[ℝ] ℝ) y| := le_abs_self _
    _ = (c / ‖x‖) * |(innerSL ℝ x : Plane →L[ℝ] ℝ) y| := by
        rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (div_nonneg hcn hxn.le)]
    _ ≤ (c / ‖x‖) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hcn hxn.le)
    _ = c * ‖y‖ := by field_simp
    _ ≤ μ.1 y := hc y

/-- There is a nonzero vector on which two given functionals agree. -/
theorem gapOutside_exists_ne_zero_eq (a b : Plane →L[ℝ] ℝ) :
    ∃ x : Plane, x ≠ 0 ∧ a x = b x := by
  have hker : LinearMap.ker ((a - b : Plane →L[ℝ] ℝ) : Plane →ₗ[ℝ] ℝ) ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, hx0, ?_⟩
  have : (a - b) x = 0 := hx
  simpa [sub_eq_zero] using this

/-- **`E_*` has a point other than two given ones.** -/
theorem gapOutside_exists_extremeSlope_ne (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ) :
    ∃ q ∈ extremeSlopes μ, q ≠ a ∧ q ≠ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx0, hxab⟩ := gapOutside_exists_ne_zero_eq a b
  have hsub : extremeSlopes μ ⊆ {ρ : Plane →L[ℝ] ℝ | ρ x = a x} := by
    intro q hq
    by_cases hqa : q = a
    · rw [hqa]; rfl
    · have := hcon q hq hqa
      show q x = a x
      rw [this, hxab]
  have hconv : Convex ℝ {ρ : Plane →L[ℝ] ℝ | ρ x = a x} :=
    convex_hyperplane (f := fun ρ : Plane →L[ℝ] ℝ => ρ x)
      (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.isLinear (a x)
  have hclosed : IsClosed {ρ : Plane →L[ℝ] ℝ | ρ x = a x} :=
    isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ x).continuous) continuous_const
  have hball : dualBall μ ⊆ {ρ : Plane →L[ℝ] ℝ | ρ x = a x} := by
    rw [← closure_convexHull_extremePoints (gapOutside_isCompact_dualBall μ)
      (gapOutside_convex_dualBall μ)]
    exact closure_minimal (convexHull_min hsub hconv) hclosed
  obtain ⟨c, hcpos, hc⟩ := AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2
  have hp := hball (gapOutside_smul_inner_mem_dualBall μ hcpos.le hc hx0 1 (by simp))
  have hm := hball (gapOutside_smul_inner_mem_dualBall μ hcpos.le hc hx0 (-1) (by simp))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  simp only [mem_ofPred_eq, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul] at hp hm
  have e : c / ‖x‖ * ‖x‖ ^ 2 = c * ‖x‖ := by field_simp
  nlinarith [mul_pos hcpos hxn]

end AhlbergHoffman.A2.Prescribed
