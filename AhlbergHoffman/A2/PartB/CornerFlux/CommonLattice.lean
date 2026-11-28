/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common

/-! # An additive cocycle is determined by the positively oriented edge coordinates -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Every unoriented neighbour pair has a positively oriented representative. -/
theorem exists_edgeIndex_of_adj {x y : Vertex} (h : grid.Adj x y) :
    ∃ e : EdgeIndex, (x = e.1 ∧ y = edgeHead e) ∨ (y = e.1 ∧ x = edgeHead e) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (h | h) | (h | h)
  · exact ⟨(x, 0), Or.inl ⟨rfl, by simpa [edgeHead] using h⟩⟩
  · exact ⟨(x, 1), Or.inl ⟨rfl, by simpa [edgeHead] using h⟩⟩
  · exact ⟨(y, 0), Or.inr ⟨rfl, by simpa [edgeHead] using h⟩⟩
  · exact ⟨(y, 1), Or.inr ⟨rfl, by simpa [edgeHead] using h⟩⟩

theorem Additive.reverse {B : Cocycle} (hB : Additive B) (x y : Vertex) :
    B x y = -B y x := by
  have h := hB x y x
  rw [hB.self x] at h
  linarith only [h]

/-- Positively oriented edge values determine an additive cocycle everywhere. -/
theorem Additive.ext_edgeValue {B C : Cocycle} (hB : Additive B) (hC : Additive C)
    (h : ∀ e : EdgeIndex, edgeValue B e = edgeValue C e) : B = C := by
  have hadj {x y : Vertex} (hxy : grid.Adj x y) : B x y = C x y := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj hxy
    · exact h e
    · rw [hB.reverse, hC.reverse]
      exact congrArg Neg.neg (h e)
  have hwalk {x y : Vertex} (p : grid.Walk x y) : B x y = C x y := by
    induction p with
    | nil => rw [hB.self, hC.self]
    | @cons u v w huv p ih => rw [hB u v w, hC u v w, hadj huv, ih]
  have hconn : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  funext x y
  obtain ⟨p⟩ := hconn.preconnected x y
  exact hwalk p

end AhlbergHoffman.A2.PartB.CornerFlux
