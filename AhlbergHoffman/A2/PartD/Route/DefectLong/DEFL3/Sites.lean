/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# Boundary sites of the forward half-plane (DEFL3)

The sites `p_j` are exactly the lattice points on one level line `n · x = s` of the normal coordinate, and
they are translated by `τ` along the index.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

/-- The normal coordinate `n · x`. -/
def dl3Level (n x : ℤ × ℤ) : ℤ := n.1 * x.1 + n.2 * x.2

theorem dl3_bdrySite_add_tangent (n t : ℤ × ℤ) (j m : ℤ) :
    bdrySite n t j + m • tangent n = bdrySite n t (j + m) := by
  ext <;> simp [bdrySite, tangent] <;> ring

theorem dl3_level_smul_tangent (n : ℤ × ℤ) (m : ℤ) : dl3Level n (m • tangent n) = 0 := by
  simp [dl3Level, tangent]; ring

theorem dl3_level_add (n x y : ℤ × ℤ) : dl3Level n (x + y) = dl3Level n x + dl3Level n y := by
  simp [dl3Level]; ring

theorem dl3_level_sub (n x y : ℤ × ℤ) : dl3Level n (x - y) = dl3Level n x - dl3Level n y := by
  simp [dl3Level]; ring

theorem dl3_mem_fwdHalfPlane_iff (n t x : ℤ × ℤ) :
    x ∈ fwdHalfPlane n t ↔ dl3Level n t ≤ dl3Level n x := by
  simp [fwdHalfPlane, halfPlane, dl3Level]

theorem dl3_level_bdrySite (n t : ℤ × ℤ) (j : ℤ) :
    dl3Level n (bdrySite n t j) = dl3Level n (bdrySite n t 0) := by
  have h := dl3_bdrySite_add_tangent n t 0 j
  have h2 := congrArg (dl3Level n) h
  rw [dl3_level_add, dl3_level_smul_tangent] at h2
  simpa using h2.symm

theorem dl3_level_bdrySite_ge (n t : ℤ × ℤ) (hn : IsAxialOrDiagonal n) (j : ℤ) :
    dl3Level n t ≤ dl3Level n (bdrySite n t j) := by
  rw [dl3_level_bdrySite]
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  simp only [bdrySite, tangent, dl3Level]
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | (exact absurd rfl h0) | (simp; try omega)

theorem dl3_exists_bdrySite (n t : ℤ × ℤ) (hn : IsAxialOrDiagonal n) (x : ℤ × ℤ)
    (hx : dl3Level n x = dl3Level n (bdrySite n t 0)) : ∃ j, bdrySite n t j = x := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  simp only [bdrySite, tangent, dl3Level] at hx ⊢
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (exact absurd rfl h0)
    | (refine ⟨x.2 - t.2, ?_⟩; ext <;> simp at hx ⊢ <;> omega)
    | (refine ⟨t.2 - x.2, ?_⟩; ext <;> simp at hx ⊢ <;> omega)
    | (refine ⟨x.1 - t.1, ?_⟩; ext <;> simp at hx ⊢ <;> omega)
    | (refine ⟨t.1 - x.1, ?_⟩; ext <;> simp at hx ⊢; omega)

theorem dl3_level_adj_le (n : ℤ × ℤ) (hn : IsAxialOrDiagonal n) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    dl3Level n y ≤ dl3Level n x + 1 ∧ dl3Level n x ≤ dl3Level n y + 1 := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  simp only [grid, SimpleGraph.fromRel_adj] at h
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  obtain ⟨-, h | h⟩ := h <;> rcases h with h | h <;> subst h <;>
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [dl3Level] <;> omega

end AhlbergHoffman.A2.PartD
