/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroAreaAux
public import AhlbergHoffman.Statements.ToPlane

public section

namespace AhlbergHoffman.A2.EndBoundary

/-- Either coordinate axis gives the prescribed chord, choosing the larger coordinate.
The multiplier may have either sign; agreement of linear forms is unaffected. -/
theorem cornerArea_chord (u : Plane) (hu : ‖u‖ = 1) :
    ∃ a : ℤ × ℤ, (a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) ∧
      ∃ β : ℝ, |β| ≤ 1 ∧ ∃ t : ℝ,
        toPlane a + β • toPlane (rotZ a) = t • u := by
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have hn : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i
    fin_cases i <;> simp [h.1, h.2]
  by_cases hc : |u 1| ≤ |u 0|
  · have h0 : u 0 ≠ 0 := by
      intro h
      have h1 : u 1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa [h] using hc) (abs_nonneg _))
      exact hn.elim (fun h' => h' h) (fun h' => h' h1)
    refine ⟨(1, 0), Or.inl rfl, u 1 / u 0, ?_, (u 0)⁻¹, ?_⟩
    · rw [abs_div, div_le_one (abs_pos.mpr h0)]
      exact hc
    · ext i
      fin_cases i <;> simp [toPlane, rotZ, div_eq_mul_inv, h0, mul_comm]
  · have hc' : |u 0| ≤ |u 1| := le_of_not_ge hc
    have h1 : u 1 ≠ 0 := by
      intro h
      have h0 : u 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa [h] using hc') (abs_nonneg _))
      exact hn.elim (fun h' => h' h0) (fun h' => h' h)
    refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), -(u 0 / u 1), ?_, (u 1)⁻¹, ?_⟩
    · rw [abs_neg, abs_div, div_le_one (abs_pos.mpr h1)]
      exact hc'
    · ext i
      fin_cases i <;> simp [toPlane, rotZ, div_eq_mul_inv, h1, mul_comm]

/-- The chord differs from its prescribed real direction by less than one transverse unit. -/
theorem cornerArea_chord_error {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1))
    (β : ℝ) (x : ℤ × ℤ) :
    toPlane x - toPlane (columnProj a β x) =
      (dotZ a x : ℝ) • (toPlane a + β • toPlane (rotZ a)) -
        (β * (dotZ a x : ℝ) - (⌊β * (dotZ a x : ℝ)⌋ : ℝ)) • toPlane (rotZ a) := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    ext i <;> fin_cases i <;>
    simp [toPlane, columnProj, dotZ, rotZ, -Int.self_sub_floor] <;> ring

/-- The two ends of every perimeter chord lie in the box used by the uniform estimate. -/
theorem cornerArea_box {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1))
    {β : ℝ} (hβ : |β| ≤ 1) {N : ℕ} {x : ℤ × ℤ} (hx : x ∈ squarePerimeter a N) :
    max |x.1| |x.2| ≤ (3 * N : ℕ) ∧
      max |(columnProj a β x).1| |(columnProj a β x).2| ≤ (3 * N : ℕ) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk4 : k < 4 * N := by simpa using hk
  have hc := Faces.zeroAreaAux_coord_bounds N k hk4
  rw [Faces.zeroAreaAux_perimeter_getElem a N k hk]
  generalize Faces.columnWalkCoord N k = c at hc ⊢
  rw [Faces.zeroAreaAux_max_abs ha, Faces.columnWalk_columnProj_coord ha]
  have he : ∀ m : ℤ, max |(m • rotZ a).1| |(m • rotZ a).2| = |m| := by
    intro m
    have h := Faces.zeroAreaAux_max_abs ha 0 m
    simpa using h
  rw [he]
  have hf := Faces.zeroAreaAux_floor_bounds hβ hc.1 hc.2.1
  push_cast
  constructor
  · rw [max_le_iff]; constructor <;> rw [abs_le] <;> constructor <;> omega
  · rw [abs_le]; constructor <;> omega

end AhlbergHoffman.A2.EndBoundary
