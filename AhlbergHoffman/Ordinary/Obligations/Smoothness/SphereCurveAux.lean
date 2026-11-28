/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The radial parametrization of the unit sphere of a plane norm

Source: Part I, Section 6. Identify the plane with `ℂ` by a linear isometry `J`,
put `e θ = J (exp (θ i)) = (cos θ, sin θ)` and `γ θ = e θ / μ (e θ)`. If `μ` is `C¹` off the origin, `γ` is `C¹`,
`2π`-periodic, has nowhere vanishing derivative, is injective on `[0, 2π)` and has range `{μ = 1}`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Ordinary.SphereCurveAux

/-- The linear isometry from `ℂ` to the plane. -/
noncomputable def J : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- The point `e θ = (cos θ, sin θ)` of the Euclidean unit circle. -/
noncomputable def dir (θ : ℝ) : Plane := J (Complex.exp (θ * Complex.I))

/-- The radial factor `1 / μ (e θ)`. -/
noncomputable def rad (μ : PlaneNorm) (θ : ℝ) : ℝ := (μ.1 (dir θ))⁻¹

/-- The radial parametrization `θ ↦ e θ / μ (e θ)` of the unit sphere of `μ`. -/
noncomputable def curve (μ : PlaneNorm) (θ : ℝ) : Plane :=
  rad μ θ • dir θ

/-- The points `e θ` have Euclidean norm `1`. -/
theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  simp [dir, Complex.norm_exp_ofReal_mul_I]

/-- The points `e θ` are nonzero. -/
theorem dir_ne_zero (θ : ℝ) : dir θ ≠ 0 := by
  intro h
  have := norm_dir θ
  simp [h] at this

/-- `e` is `2π`-periodic. -/
theorem dir_add_two_pi (θ : ℝ) : dir (θ + 2 * Real.pi) = dir θ := by
  simp only [dir]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- A norm is positive at each `e θ`. -/
theorem normFn_pos (μ : PlaneNorm) (θ : ℝ) : 0 < μ.1 (dir θ) :=
  lt_of_le_of_ne (apply_nonneg _ _) (fun h0 => dir_ne_zero θ (μ.2 _ h0.symm))

/-- The radial factor is positive. -/
theorem rad_pos (μ : PlaneNorm) (θ : ℝ) : 0 < rad μ θ :=
  inv_pos.2 (normFn_pos μ θ)

/-- The complex exponential `θ ↦ exp (θ i)` is `C¹`. -/
theorem contDiff_cdir : ContDiff ℝ 1 (fun θ : ℝ => Complex.exp (θ * Complex.I)) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- `e` is `C¹`. -/
theorem contDiff_dir : ContDiff ℝ 1 dir :=
  J.contDiff.comp contDiff_cdir

/-- `θ ↦ μ (e θ)` is `C¹` when `μ` is `C¹` off the origin. -/
theorem contDiff_normFn (μ : PlaneNorm)
    (h : ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0}) :
    ContDiff ℝ 1 (fun θ => μ.1 (dir θ)) :=
  h.comp_contDiff contDiff_dir (fun θ => dir_ne_zero θ)

/-- The radial factor is `C¹`. -/
theorem contDiff_rad (μ : PlaneNorm)
    (h : ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0}) :
    ContDiff ℝ 1 (rad μ) :=
  (contDiff_normFn μ h).inv (fun θ => (normFn_pos μ θ).ne')

/-- The radial parametrization is `C¹`. -/
theorem contDiff_curve (μ : PlaneNorm)
    (h : ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0}) :
    ContDiff ℝ 1 (curve μ) :=
  (contDiff_rad μ h).smul contDiff_dir

/-- The radial parametrization is `2π`-periodic. -/
theorem periodic_curve (μ : PlaneNorm) :
    Function.Periodic (curve μ) (2 * Real.pi) := by
  intro θ
  simp only [curve, rad, dir_add_two_pi]

/-- The Euclidean norm of the radial parametrization is the radial factor. -/
theorem norm_curve (μ : PlaneNorm) (θ : ℝ) : ‖curve μ θ‖ = rad μ θ := by
  simp [curve, norm_smul, norm_dir, abs_of_pos (rad_pos μ θ)]

/-- The radial parametrization has nowhere vanishing derivative: in complex coordinates the derivative is
`(c' + c i) exp (θ i)` with `c = 1 / μ (e θ) > 0`, whose imaginary part is `c`. -/
theorem deriv_curve_ne_zero (μ : PlaneNorm)
    (h : ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0}) (t : ℝ) :
    deriv (curve μ) t ≠ 0 := by
  have hc : HasDerivAt (rad μ) (deriv (rad μ) t) t :=
    ((contDiff_rad μ h).differentiable one_ne_zero t).hasDerivAt
  have he : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have hg := hc.smul he
  have hJ := (J.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hg
  have hcurve : curve μ = (J.toLinearIsometry.toContinuousLinearMap) ∘ (rad μ • fun θ : ℝ => Complex.exp (θ * Complex.I)) := by
    funext θ
    simp only [curve, dir, Function.comp_apply]
    exact (map_smul J.toLinearIsometry.toContinuousLinearMap _ _).symm
  rw [hcurve, hJ.deriv]
  intro h0
  have h1 : rad μ t • (Complex.exp (t * Complex.I) * Complex.I) +
      deriv (rad μ) t • Complex.exp (t * Complex.I) = 0 :=
    (map_eq_zero_iff J.toLinearIsometry.toContinuousLinearMap J.injective).1 h0
  have h2 : (((rad μ t : ℝ) : ℂ) * Complex.I + ((deriv (rad μ) t : ℝ) : ℂ)) *
      Complex.exp (t * Complex.I) = 0 := by
    rw [← h1]
    simp only [Complex.real_smul]
    ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have := congrArg Complex.im h3
    simp at this
    exact (rad_pos μ t).ne' this
  · exact Complex.exp_ne_zero _ h3

/-- The radial parametrization is injective on `[0, 2π)`. -/
theorem injOn_curve (μ : PlaneNorm) :
    Set.InjOn (curve μ) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  have hr : rad μ s = rad μ t := by
    rw [← norm_curve, ← norm_curve, hst]
  have hd : dir s = dir t := by
    have : rad μ s • dir s = rad μ s • dir t := by
      simp only [curve] at hst
      rw [hst, ← hr]
    exact smul_right_injective _ (rad_pos μ s).ne' this
  have hc : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := J.injective hd
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have hn' : ((s : ℂ) - t - n * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hn
  have hn'' : (s : ℂ) - t - n * (2 * Real.pi) = 0 :=
    (mul_eq_zero.1 hn').resolve_right Complex.I_ne_zero
  have hnr : s - t - n * (2 * Real.pi) = 0 := by exact_mod_cast hn''
  have hpi := Real.pi_pos
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have h1 : (n : ℝ) < 1 := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  have h2 : (-1 : ℝ) < n := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  have : n = 0 := by omega
  subst this
  simp only [Int.cast_zero, zero_mul, sub_zero] at hnr
  linarith

/-- The radial parametrization lies on the unit sphere of `μ`. -/
theorem mu_curve (μ : PlaneNorm) (θ : ℝ) : μ.1 (curve μ θ) = 1 := by
  have := normFn_pos μ θ
  simp only [curve, rad, map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_pos this]
  exact inv_mul_cancel₀ this.ne'

/-- The range of the radial parametrization is the unit sphere of `μ`. -/
theorem range_curve (μ : PlaneNorm) :
    Set.range (curve μ) = {x : Plane | μ.1 x = 1} := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact mu_curve μ θ
  · intro hx
    change μ.1 x = 1 at hx
    set z : ℂ := J.symm x with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        have := J.apply_symm_apply x
        rw [← hz, h0, map_zero] at this
        exact this.symm
      rw [hx0, map_zero] at hx
      exact zero_ne_one hx
    refine ⟨z.arg, ?_⟩
    have hxz : x = ‖z‖ • dir z.arg := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      have h2 : x = J z := (J.apply_symm_apply x).symm
      rw [h2]
      conv_lhs => rw [← h1]
      simp only [dir]
      rw [← Complex.real_smul, map_smul]
    have hmu : ‖z‖ * μ.1 (dir z.arg) = 1 := by
      have := hx
      rw [hxz, map_smul_eq_mul, norm_norm] at this
      exact this
    have hrad : rad μ z.arg = ‖z‖ := by
      have := normFn_pos μ z.arg
      simp only [rad]
      field_simp
      linarith
    simp only [curve, hrad]
    exact hxz.symm

end AhlbergHoffman.Ordinary.SphereCurveAux
