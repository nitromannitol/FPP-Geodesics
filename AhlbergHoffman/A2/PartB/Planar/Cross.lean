/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Planar.Cross.Basic
public import AhlbergHoffman.A2.PartB.Planar.Cross.Geometry
public import AhlbergHoffman.A2.PartC.WedgeAux.Bridge

/-!
# A simple lattice cycle outside a box does not let a boundary vertex reach infinity

A simple lattice cycle `c` with all vertices of sup-norm at least `n`, one dart on the boundary of
the box `K_n` whose outer face escapes to infinity, separates every vertex `g₀` of `K_n` from every
vertex `q` that escapes to infinity, along walks avoiding the vertices of `c`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB

open AhlbergHoffman.Planar

/-- Separation by a simple lattice cycle around the box `K_n`. The cycle `c` lies in the bounding
box `[A, B]` and outside the open box (`H1`); a dart `(a, b)` of `c` has both ends on `∂K_n`; the
square `s` is a face of this dart and has a corner `o` of sup-norm `n + 1` (so it is the face
outside `K_n`) from which a walk avoiding `c` leaves the bounding box; a vertex `g₀` of `∂K_n` is
joined by a walk avoiding `c` to a vertex `q`, which is joined by a walk avoiding `c` to a vertex
outside the bounding box. This is impossible. -/
theorem false_of_cycle_around_box {u : ℤ × ℤ} {c : squareLattice.Walk u u} (hc : c.IsCycle)
    {n : ℤ} (hn : 1 ≤ n) {A B : ℤ × ℤ} (hAB : ∀ v ∈ c.support, v ∈ Set.Icc A B)
    (H1 : ∀ v ∈ c.support, n ≤ max |v.1| |v.2|)
    {a b : ℤ × ℤ} (hab : (a, b) ∈ c.darts.map (·.toProd))
    (ha : max |a.1| |a.2| = n) (hb : max |b.1| |b.2| = n)
    {s o x₀ : ℤ × ℤ} (hs : s = leftFace a b ∨ s = rightFace a b) (hos : ∃ i, face o i = s)
    (ho : max |o.1| |o.2| = n + 1) (Q₀ : squareLattice.Walk o x₀)
    (hQ₀ : ∀ v ∈ Q₀.support, v ∉ c.support) (hx₀ : x₀ ∉ Set.Icc A B)
    {g₀ q x₁ : ℤ × ℤ} (hg : max |g₀.1| |g₀.2| = n) (γ : squareLattice.Walk g₀ q)
    (hγ : ∀ v ∈ γ.support, v ∉ c.support) (Q : squareLattice.Walk q x₁)
    (hQ : ∀ v ∈ Q.support, v ∉ c.support) (hx₁ : x₁ ∉ Set.Icc A B) : False := by
  have hadj : squareLattice.Adj a b := by
    obtain ⟨d, _, he⟩ := List.mem_map.mp hab
    have h := d.adj
    rwa [show d.fst = a from congrArg Prod.fst he, show d.snd = b from congrArg Prod.snd he] at h
  have hne := AhlbergHoffman.A2.PartC.winding_leftFace_ne_rightFace hc hab
  have hoc : o ∉ c.support := hQ₀ o Q₀.start_mem_support
  have hgc : g₀ ∉ c.support := hγ g₀ γ.start_mem_support
  obtain ⟨i₀, hi₀⟩ := hos
  -- the winding number of the outer face is zero
  have hW₀ : winding c s = 0 := by
    rw [← hi₀, winding_face_eq hoc, winding_eq_of_walk c Q₀ hQ₀]
    exact winding_eq_zero_of_notMem_Icc c hAB hx₀
  -- the winding number at `g₀` is zero
  have hWg : winding c g₀ = 0 := by
    rw [winding_eq_of_walk c γ hγ, winding_eq_of_walk c Q hQ]
    exact winding_eq_zero_of_notMem_Icc c hAB hx₁
  -- the other face of `(a, b)` lies in the closed box
  obtain ⟨δ, rfl⟩ := adj_iff_exists_unitVec.1 hadj
  have hl : leftFace a (a + unitVec δ) = face a δ := by
    rw [leftFace, add_sub_cancel_left, dirIndex_unitVec]
  have hr : rightFace a (a + unitVec δ) = face a (δ - 1) := by
    rw [rightFace, add_sub_cancel_left, dirIndex_unitVec]
  rw [hl, hr] at hs hne
  have hbn : max |(a + unitVec δ).1| |(a + unitVec δ).2| = n := hb
  -- the other face of `(a, b)`
  obtain ⟨t, ht, htne⟩ : ∃ t, (t = face a δ ∨ t = face a (δ - 1)) ∧ t ≠ s := by
    rcases hs with rfl | rfl
    · exact ⟨face a (δ - 1), Or.inr rfl, fun h => hne (by rw [h])⟩
    · exact ⟨face a δ, Or.inl rfl, fun h => hne (by rw [h])⟩
  have hrange := other_face_in_box ha hbn hs ht htne hi₀ ho
  obtain ⟨v', hv', hv'1, hv'2⟩ := exists_inBox_corner hrange.1 hrange.2.1 hrange.2.2.1 hrange.2.2.2
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5, hL6⟩ := exists_square_in_box hn hg
  obtain ⟨v₁, hv₁, hv₁1, hv₁2⟩ := exists_inBox_corner hL3 hL4 hL5 hL6
  obtain ⟨j, hj⟩ := exists_face_eq hv'1 hv'2
  obtain ⟨k, hk⟩ := exists_face_eq hL1 hL2
  obtain ⟨m, hm⟩ := exists_face_eq hv₁1 hv₁2
  have hW1 : winding c g₀ = winding c v₁ := winding_eq_of_corners hgc (notMem_of_inBox H1 hv₁) hk hm
  obtain ⟨p, hp⟩ := exists_walk_inBox hv₁ hv'
  have hW2 : winding c v₁ = winding c v' :=
    winding_eq_of_walk c p fun x hx => notMem_of_inBox H1 (hp x hx)
  have hW3 : winding c t = winding c v' := by
    rw [← hj, winding_face_eq (notMem_of_inBox H1 hv')]
  have hWt : winding c t = 0 := by rw [hW3, ← hW2, ← hW1, hWg]
  apply hne
  rcases hs with h | h <;> rcases ht with h' | h'
  · exact absurd (h'.trans h.symm) htne
  · rw [← h, ← h', hW₀, hWt]
  · rw [← h, ← h', hW₀, hWt]
  · exact absurd (h'.trans h.symm) htne

end AhlbergHoffman.A2.PartB
