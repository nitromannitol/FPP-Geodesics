/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Norm
public import AhlbergHoffman.A2.PartB.LateAux.Confine.Staircase
/-!
# The outer face of a dart of the box boundary
-/
@[expose] public section
open AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

/-- A dart from the middle `n e` of a side of the box to a neighbour on the boundary has a face
with the corner `n e + e`. -/
theorem face_outer {n : ℤ} (hn : 1 ≤ n) {e : ℤ × ℤ} (he : IsUnitStep e) {a b : ℤ × ℤ}
    (ha : a = (n * e.1, n * e.2)) (hadj : squareLattice.Adj a b) (hb : nrm b = n) :
    (∃ i, face (a + e) i = leftFace a b) ∨ (∃ i, face (a + e) i = rightFace a b) := by
  have h3 : (-1 : Fin 4) = 3 := rfl
  obtain ⟨δ, rfl⟩ := adj_iff_exists_unitVec.1 hadj
  rw [leftFace, rightFace, add_sub_cancel_left, dirIndex_unitVec]
  unfold nrm at hb
  simp only [abs_eq_max_neg] at hb
  rcases he with rfl | rfl | rfl | rfl <;> subst ha <;> fin_cases δ <;> simp [unitVec] at hb
  · omega
  · refine Or.inr ⟨1, ?_⟩
    ext <;> simp [face]
  · omega
  · refine Or.inl ⟨2, ?_⟩
    ext <;> simp [face]
  · omega
  · refine Or.inl ⟨0, ?_⟩
    ext <;> simp [face]
    omega
  · omega
  · refine Or.inr ⟨3, ?_⟩
    ext <;> simp [face]
    omega
  · refine Or.inl ⟨3, ?_⟩
    ext <;> simp [face]
  · omega
  · refine Or.inr ⟨2, ?_⟩
    ext <;> simp [face]
  · omega
  · refine Or.inr ⟨0, ?_⟩
    ext <;> simp [face, h3]
    omega
  · omega
  · refine Or.inl ⟨1, ?_⟩
    ext <;> simp [face]
    omega
  · omega

end AhlbergHoffman.A2.PartB.Late
