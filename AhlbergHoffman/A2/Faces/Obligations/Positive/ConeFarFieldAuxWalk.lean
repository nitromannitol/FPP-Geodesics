/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Lattice walks in arbitrary half-planes -/

public section

open SimpleGraph

namespace AhlbergHoffman.A2.Faces

open Planar

private theorem coneFarField_affine_interval (a b : ℝ) {x l r : ℝ}
    (hx : l ≤ x ∧ x ≤ r ∨ r ≤ x ∧ x ≤ l) :
    a * x + b ≤ max (a * l + b) (a * r + b) := by
  rcases le_total 0 a with ha | ha
  · rcases hx with hx | hx
    · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) le_rfl).trans (le_max_right _ _)
    · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) le_rfl).trans (le_max_left _ _)
  · rcases hx with hx | hx
    · exact (add_le_add (mul_le_mul_of_nonpos_left hx.1 ha) le_rfl).trans (le_max_left _ _)
    · exact (add_le_add (mul_le_mul_of_nonpos_left hx.1 ha) le_rfl).trans (le_max_right _ _)

/-- Horizontal walks stay below the greater of the endpoint values of a linear form. -/
theorem coneFarField_hWalk_bound (a b : ℝ) (y x x' : ℤ) {v : ℤ × ℤ}
    (hv : v ∈ (hWalk y x x').support) :
    a * v.1 + b * v.2 ≤ max (a * x + b * y) (a * x' + b * y) := by
  obtain ⟨hy, hx⟩ := mem_support_hWalk hv
  rw [hy]
  apply coneFarField_affine_interval
  rcases hx with hx | hx
  · exact Or.inl ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
  · exact Or.inr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩

/-- Vertical walks satisfy the same bound. -/
theorem coneFarField_vWalk_bound (a b : ℝ) (x y y' : ℤ) {v : ℤ × ℤ}
    (hv : v ∈ (vWalk x y y').support) :
    a * v.1 + b * v.2 ≤ max (a * x + b * y) (a * x + b * y') := by
  obtain ⟨hx, hy⟩ := mem_support_vWalk hv
  rw [hx]
  simp only [add_comm (a * (x : ℝ))]
  apply coneFarField_affine_interval
  rcases hy with hy | hy
  · exact Or.inl ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
  · exact Or.inr ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩

/-- Any two lattice points in a half-plane can be joined inside that half-plane.
One of the two coordinate corners is no higher than the higher endpoint. -/
theorem coneFarField_halfplane_walk (a b : ℝ) (z z' : ℤ × ℤ) :
    ∃ p : squareLattice.Walk z z', ∀ v ∈ p.support,
      a * v.1 + b * v.2 ≤ max (a * z.1 + b * z.2) (a * z'.1 + b * z'.2) := by
  let B := max (a * (z.1 : ℝ) + b * z.2) (a * z'.1 + b * z'.2)
  have hz : a * (z.1 : ℝ) + b * z.2 ≤ B := le_max_left _ _
  have hz' : a * (z'.1 : ℝ) + b * z'.2 ≤ B := le_max_right _ _
  by_cases hc : a * (z'.1 : ℝ) + b * z.2 ≤ B
  · refine ⟨((hWalk z.2 z.1 z'.1).append (vWalk z'.1 z.2 z'.2)).copy
      (Prod.eta z) (Prod.eta z'), ?_⟩
    intro v hv
    rw [Walk.support_copy, Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact (coneFarField_hWalk_bound a b _ _ _ hv).trans (max_le hz hc)
    · exact (coneFarField_vWalk_bound a b _ _ _ hv).trans (max_le hc hz')
  · have hd : a * (z.1 : ℝ) + b * z'.2 ≤ B := by linarith
    refine ⟨((vWalk z.1 z.2 z'.2).append (hWalk z'.2 z.1 z'.1)).copy
      (Prod.eta z) (Prod.eta z'), ?_⟩
    intro v hv
    rw [Walk.support_copy, Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact (coneFarField_vWalk_bound a b _ _ _ hv).trans (max_le hz hd)
    · exact (coneFarField_hWalk_bound a b _ _ _ hv).trans (max_le hd hz')

/-- Side membership is constant in any half-plane avoiding the line. -/
theorem coneFarField_halfplane_side {ℓ : ℤ → ℤ × ℤ} (a b B : ℝ)
    (hoff : ∀ n, B < a * (ℓ n).1 + b * (ℓ n).2) {z z' : ℤ × ℤ}
    (hz : a * z.1 + b * z.2 ≤ B) (hz' : a * z'.1 + b * z'.2 ≤ B) :
    IsLeftOf ℓ z ↔ IsLeftOf ℓ z' := by
  obtain ⟨p, hp⟩ := coneFarField_halfplane_walk a b z z'
  have havoid : ∀ v ∈ p.support, v ∉ Set.range ℓ := by
    intro v hv hmem
    obtain ⟨n, rfl⟩ := hmem
    exact (not_le_of_gt (hoff n)) ((hp _ hv).trans (max_le hz hz'))
  exact ⟨fun h => h.of_walk p havoid, fun h => h.of_walk p.reverse (by
    intro v hv
    exact havoid v (by simpa using hv))⟩

/-- Coordinate evaluation of a plane linear form on the lattice. -/
theorem coneFarField_linear_coords (f : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    f (toPlane z) = f (toPlane (1, 0)) * z.1 + f (toPlane (0, 1)) * z.2 := by
  have he : toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Linear-functional version of the half-plane side lemma. -/
theorem coneFarField_linear_side {ℓ : ℤ → ℤ × ℤ} (f : Plane →L[ℝ] ℝ) (B : ℝ)
    (hoff : ∀ n, B < f (toPlane (ℓ n))) {z z' : ℤ × ℤ}
    (hz : f (toPlane z) ≤ B) (hz' : f (toPlane z') ≤ B) :
    IsLeftOf ℓ z ↔ IsLeftOf ℓ z' := by
  rw [coneFarField_linear_coords f z] at hz
  rw [coneFarField_linear_coords f z'] at hz'
  exact coneFarField_halfplane_side _ _ B (fun n => by
    rw [← coneFarField_linear_coords f (ℓ n)]
    exact hoff n) hz hz'

end AhlbergHoffman.A2.Faces
