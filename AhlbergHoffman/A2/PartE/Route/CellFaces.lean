/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Planar.Faces
public import AhlbergHoffman.Infra.Planar.LineWinding

/-!
# Cell faces of crossed edges and sides at a cell

Cell form of the crossing system.

* `crossedEdge_faces_route`: the squares to the left and to the right of the step
  `x̃_n^+ → x̃_n^-` are the cells `q_{n-1}` and `q_n` of the crossing system. The crossed edge `ẽ_n` is
  the edge `i_n` of the cell `q_n`, run from `corner q i` to `corner q (i + 1)`, and the successor
  `crossAt D ξ (n - 1)` of `crossAt D ξ n` has the cell `q_n + step i_n`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The cells of a crossed edge: its left face is the cell of `crossAt D ξ (n - 1)` and its right face
the cell of `crossAt D ξ n`. -/
theorem crossedEdge_faces_route {D : VarData} (ξ : CrossState D) (n : ℤ) :
    Planar.leftFace (xPlus D ξ n) (xMinus D ξ n) = (crossAt D ξ (n - 1)).q ∧
      Planar.rightFace (xPlus D ξ n) (xMinus D ξ n) = (crossAt D ξ n).q := by
  have hn : crossAt D ξ (n - 1) = crossingSuccessor D.L D.b (crossAt D ξ n) := by
    rw [show n - 1 = -1 + n by ring, crossAt_add, crossAt_neg_one]
  unfold xPlus xMinus
  refine ⟨?_, ?_⟩
  · rw [leftFace_corner, hn]
    rfl
  · rw [rightFace_corner]

end AhlbergHoffman.A2.PartE
