/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Only finitely many ancestors in a translated cone: helpers

A lattice point of Euclidean norm below `R` has both coordinates of absolute value below `R`, so
there are only finitely many of them (`ancCone_finite_norm_lt`).
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- Each coordinate of a lattice point is at most its Euclidean norm. -/
theorem ancCone_abs_fst_le_norm (z : ℤ × ℤ) : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.abs_le_sqrt
  simp [toPlane]
  nlinarith [sq_nonneg (z.2 : ℝ)]

/-- Each coordinate of a lattice point is at most its Euclidean norm. -/
theorem ancCone_abs_snd_le_norm (z : ℤ × ℤ) : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.abs_le_sqrt
  simp [toPlane]
  nlinarith [sq_nonneg (z.1 : ℝ)]

/-- Only finitely many lattice points have Euclidean norm below `R`. -/
theorem ancCone_finite_norm_lt (R : ℝ) : {z : ℤ × ℤ | ‖toPlane z‖ < R}.Finite := by
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
  intro z hz
  have h1 := (ancCone_abs_fst_le_norm z).trans_lt hz
  have h2 := (ancCone_abs_snd_le_norm z).trans_lt hz
  have h1' := (abs_le.mp h1.le)
  have h2' := (abs_le.mp h2.le)
  have hc : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : (-(⌈R⌉ : ℝ)) ≤ (z.1 : ℝ) := by linarith [h1'.1]
    exact_mod_cast this
  · have : (z.1 : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith [h1'.2]
    exact_mod_cast this
  · have : (-(⌈R⌉ : ℝ)) ≤ (z.2 : ℝ) := by linarith [h2'.1]
    exact_mod_cast this
  · have : (z.2 : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith [h2'.2]
    exact_mod_cast this

end AhlbergHoffman.A2.Faces
