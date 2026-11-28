/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# A norm on the plane differentiable off the origin is `C¹` there

Source: Part I, Section 6 (supports are unique, lie in a compact dual ball and
vary continuously, so `Dμ(u) = F_u` is continuous off the origin: "continuity of the derivative").
-/

public section

open Set

namespace AhlbergHoffman.Ordinary

/-- **The derivative of the norm is continuous off the origin** (Part I, Section 6). A norm on the plane that is
differentiable at every nonzero point is continuously differentiable on the complement of the origin. -/
theorem contDiffOn_planeNorm_of_differentiableAt (μ : PlaneNorm)
    (h : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) :
    ContDiffOn ℝ 1 μ.1 {x : Plane | x ≠ 0} := by
  have hopen : IsOpen {x : Plane | x ≠ 0} := isOpen_ne
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx => (h x hx).differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.2 (Convex.continuousOn_fderiv μ.2 h)

end AhlbergHoffman.Ordinary
