/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.Planar.Square

/-!
# Winding numbers of faces at lattice vertices and in an open box

Combinatorial helpers for the separation lemma of `Planar/Cross.lean`: the winding number of a
square equals that of every corner off the walk, and the open box of vertices is connected by
walks that stay in it.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB

open AhlbergHoffman.Planar

/-- A vertex off a closed lattice walk has the winding number of each of the four squares at it. -/
theorem winding_face_eq {u : ℤ × ℤ} {c : squareLattice.Walk u u} {v : ℤ × ℤ} (hv : v ∉ c.support)
    (i : Fin 4) : winding c (face v i) = winding c v :=
  (isWindingPair_winding c).face_eq_of_untouched (fun _ => walkNet_eq_zero_of_notMem hv _) i

/-- Two vertices off the walk that are corners of the same square have the same winding number. -/
theorem winding_eq_of_corners {u : ℤ × ℤ} {c : squareLattice.Walk u u} {v w L : ℤ × ℤ}
    (hv : v ∉ c.support) (hw : w ∉ c.support) {i j : Fin 4} (hi : face v i = L)
    (hj : face w j = L) : winding c v = winding c w := by
  rw [← winding_face_eq hv i, ← winding_face_eq hw j, hi, hj]

/-- A vertex lying in the square with lower-left corner `L` is `face v i` for some `i`. -/
theorem exists_face_eq {v L : ℤ × ℤ} (h1 : v.1 = L.1 ∨ v.1 = L.1 + 1)
    (h2 : v.2 = L.2 ∨ v.2 = L.2 + 1) : ∃ i, face v i = L := by
  obtain ⟨x, y⟩ := v
  obtain ⟨lx, ly⟩ := L
  simp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, by simp [face]⟩
  · exact ⟨1, by simp [face]⟩
  · exact ⟨2, by simp [face]⟩

/-- A square inside the closed box `[-n, n]²` has a corner in the open box. -/
theorem exists_inBox_corner {n : ℤ} {L : ℤ × ℤ} (h1 : -n ≤ L.1) (h2 : L.1 ≤ n - 1)
    (h3 : -n ≤ L.2) (h4 : L.2 ≤ n - 1) :
    ∃ v, InBox n v ∧ (v.1 = L.1 ∨ v.1 = L.1 + 1) ∧ (v.2 = L.2 ∨ v.2 = L.2 + 1) := by
  refine ⟨(if L.1 = -n then L.1 + 1 else L.1, if L.2 = -n then L.2 + 1 else L.2), ?_, ?_, ?_⟩
  · simp only [InBox]; split_ifs <;> omega
  · simp only; split_ifs <;> omega
  · simp only; split_ifs <;> omega

/-- Any two vertices of the open box are joined by a walk inside the open box. -/
theorem exists_walk_inBox {n : ℤ} {v w : ℤ × ℤ} (hv : InBox n v) (hw : InBox n w) :
    ∃ p : squareLattice.Walk v w, ∀ x ∈ p.support, InBox n x := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  refine ⟨((hWalk y x x').append (vWalk x' y y')), fun z hz => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  simp only [InBox] at hv hw ⊢
  rcases hz with hz | hz
  · have := mem_support_hWalk hz; omega
  · have := mem_support_vWalk hz; omega

/-- A vertex of the open box is not on a walk all of whose vertices have sup-norm at least `n`. -/
theorem notMem_of_inBox {u : ℤ × ℤ} {c : squareLattice.Walk u u} {n : ℤ}
    (H1 : ∀ v ∈ c.support, n ≤ max |v.1| |v.2|) {v : ℤ × ℤ} (hv : InBox n v) :
    v ∉ c.support := fun h => by
  have := H1 v h
  simp only [InBox] at hv
  rw [le_max_iff, le_abs', le_abs'] at this
  omega

end AhlbergHoffman.A2.PartB
