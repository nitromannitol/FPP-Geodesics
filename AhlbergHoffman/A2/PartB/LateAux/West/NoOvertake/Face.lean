/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Face
/-!
# The outer face of a dart of the box boundary, at any boundary point
-/
@[expose] public section
open AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

/-- The unit square at `p` is `p` plus the unit square at the origin. -/
private theorem face_add_zero (p : ℤ × ℤ) (k : Fin 4) : face p k = p + face 0 k := by
  fin_cases k <;> simp [face, sub_eq_add_neg]

/-- Unit squares at `p + w` and `p` that differ by the offset `w`. -/
private theorem face_add_shift {p w : ℤ × ℤ} {i k : Fin 4} (h : w + face 0 i = face 0 k) :
    face (p + w) i = face p k := by
  rw [face_add_zero (p + w) i, face_add_zero p k, add_assoc, h]

/-- A step `e` opposite to `w` gives `a + e = a - w`. -/
private theorem add_eq_sub_of {a e w : ℤ × ℤ} (h : e = -w) : a + e = a - w := by
  rw [h, sub_eq_add_neg]

/-- A step `e` equal to `w` gives `b = b + e - w`. -/
private theorem eq_add_sub_of {b e w : ℤ × ℤ} (h : e = w) : b = b + e - w := by
  rw [h, add_sub_cancel_right]

/-- A dart from a boundary point `a` of the box `K_n` to a boundary neighbour `b` not behind the
outward step `u` has a face with the corner `a + u` of sup norm `n + 1`. -/
theorem face_outer' {u : ℤ × ℤ} (hu : IsUnitStep u) {a b : ℤ × ℤ}
    (hadj : squareLattice.Adj a b) (hbu : b ≠ a - u) :
    (∃ i, face (a + u) i = leftFace a b) ∨ (∃ i, face (a + u) i = rightFace a b) := by
  obtain ⟨δ, rfl⟩ := adj_iff_exists_unitVec.1 hadj
  rw [leftFace, rightFace, add_sub_cancel_left, dirIndex_unitVec]
  rcases hu with rfl | rfl | rfl | rfl <;> fin_cases δ
  · exact Or.inl ⟨1, face_add_shift (by decide)⟩
  · exact Or.inr ⟨1, face_add_shift (by decide)⟩
  · exact (hbu (add_eq_sub_of (by decide))).elim
  · exact Or.inl ⟨2, face_add_shift (by decide)⟩
  · exact (hbu (add_eq_sub_of (by decide))).elim
  · exact Or.inl ⟨0, face_add_shift (by decide)⟩
  · exact Or.inl ⟨3, face_add_shift (by decide)⟩
  · exact Or.inr ⟨3, face_add_shift (by decide)⟩
  · exact Or.inl ⟨3, face_add_shift (by decide)⟩
  · exact Or.inl ⟨2, face_add_shift (by decide)⟩
  · exact Or.inr ⟨2, face_add_shift (by decide)⟩
  · exact (hbu (add_eq_sub_of (by decide))).elim
  · exact Or.inr ⟨0, face_add_shift (by decide)⟩
  · exact (hbu (add_eq_sub_of (by decide))).elim
  · exact Or.inl ⟨1, face_add_shift (by decide)⟩
  · exact Or.inl ⟨0, face_add_shift (by decide)⟩

/-- The same for a dart `(b, a)` ending at the boundary point `a`. -/
theorem face_outer_end {u : ℤ × ℤ} (hu : IsUnitStep u) {a b : ℤ × ℤ}
    (hadj : squareLattice.Adj b a) (hbu : b ≠ a - u) :
    (∃ i, face (a + u) i = leftFace b a) ∨ (∃ i, face (a + u) i = rightFace b a) := by
  obtain ⟨δ, hδ⟩ := adj_iff_exists_unitVec.1 hadj
  rw [leftFace, rightFace, hδ, add_sub_cancel_left, dirIndex_unitVec]
  subst hδ
  rw [add_assoc]
  rcases hu with rfl | rfl | rfl | rfl <;> fin_cases δ
  · exact (hbu (eq_add_sub_of (by decide))).elim
  · exact Or.inr ⟨2, face_add_shift (by decide)⟩
  · exact Or.inl ⟨2, face_add_shift (by decide)⟩
  · exact Or.inl ⟨1, face_add_shift (by decide)⟩
  · exact Or.inl ⟨0, face_add_shift (by decide)⟩
  · exact Or.inl ⟨3, face_add_shift (by decide)⟩
  · exact (hbu (eq_add_sub_of (by decide))).elim
  · exact Or.inr ⟨0, face_add_shift (by decide)⟩
  · exact Or.inl ⟨2, face_add_shift (by decide)⟩
  · exact (hbu (eq_add_sub_of (by decide))).elim
  · exact Or.inr ⟨3, face_add_shift (by decide)⟩
  · exact Or.inl ⟨3, face_add_shift (by decide)⟩
  · exact Or.inr ⟨1, face_add_shift (by decide)⟩
  · exact Or.inl ⟨1, face_add_shift (by decide)⟩
  · exact Or.inl ⟨0, face_add_shift (by decide)⟩
  · exact (hbu (eq_add_sub_of (by decide))).elim

end AhlbergHoffman.A2.PartB.Late
