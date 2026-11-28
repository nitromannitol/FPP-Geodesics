/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import AhlbergHoffman.Ordinary.Obligations.Smoothness.SphereCurveAux

/-!
# The unit sphere of a `C¹` norm on the plane is a regular `C¹` closed curve

Source: Part I, Section 6 (for `e(θ) = (cos θ, sin θ)` the radial parametrization
`e(θ)/μ(e(θ))` has determinant with its derivative equal to `1/μ(e(θ))²`; this is a regular `C¹` parametrization of
`∂B = {μ = 1}`).
-/

public section

open Set

namespace AhlbergHoffman.Ordinary

/-- **The radial parametrization is a regular `C¹` parametrization of the unit sphere** (Part I, Section 6). If a norm
on the plane is `C¹` off the origin, its unit sphere `{x | μ x = 1}` is the range of a `C¹`, `2π`-periodic map with
nowhere vanishing derivative that is injective on one period `[0, 2π)`. -/
theorem sphere_regularC1Curve_of_contDiffOn (μ : PlaneNorm)
    (h : ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0}) :
    ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      Set.range γ = {x : Plane | μ.1 x = 1} := by
  exact ⟨SphereCurveAux.curve μ, SphereCurveAux.contDiff_curve μ h, SphereCurveAux.periodic_curve μ,
    SphereCurveAux.deriv_curve_ne_zero μ h, SphereCurveAux.injOn_curve μ, SphereCurveAux.range_curve μ⟩

end AhlbergHoffman.Ordinary
