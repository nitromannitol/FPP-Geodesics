/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket

/-!
# Closed pockets

Derived from the line and cell-side statements.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F124 (hF122 : Stmt.F122) (hF123 : Stmt.F123) : Stmt.F124 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF122 P hP hC hr₁ hr₂, hF123 P hP hC hr₁ hr₂] with ω hline hside
  intro ξ hω hξ m n
  have hl := ((hline ξ hω hξ).2.2 m).1
  have hs := hside ξ hω hξ m n
  have right {z : Vertex} (hz : ¬ Planar.IsLeftOf (pocketLine C r₁ r₂ ξ m) z) :
      z ∈ pocketClosure C r₁ r₂ ξ m := by
    by_cases hmem : z ∈ Set.range (pocketLine C r₁ r₂ ξ m)
    · exact Or.inr hmem
    · exact Or.inl ((Planar.isLeftOf_or_isRightOf hl hmem).resolve_left hz)
  have left {z : Vertex} (hz : ¬ Planar.IsRightOf (pocketLine C r₁ r₂ ξ m) z) :
      z ∈ outerVertices C r₁ r₂ ξ m ∪ Set.range (pocketLine C r₁ r₂ ξ m) := by
    by_cases hmem : z ∈ Set.range (pocketLine C r₁ r₂ ξ m)
    · exact Or.inr hmem
    · exact Or.inl ((Planar.isLeftOf_or_isRightOf hl hmem).resolve_right hz)
  constructor
  · intro hmn
    exact ⟨right ((hs _).1 hmn.le), right ((hs _).1 hmn.le)⟩
  · intro hnm
    exact ⟨left ((hs _).2 hnm), left ((hs _).2 hnm)⟩

end AhlbergHoffman.A2.PartF
