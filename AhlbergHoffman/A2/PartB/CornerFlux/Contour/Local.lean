/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common

/-!
# Local pairing of crossings inside one lattice square

A square has the corners `0 = q`, `1 = q + (1,0)`, `2 = q + (1,1)`, `3 = q + (0,1)` and the edges
`i` from corner `i` to corner `i + 1` (bottom, right, top, left).  With the diagonal from corner
`0` to corner `2`, the crossings of a regular level on the boundary edges are paired by the
triangle segments: `partner` is the other crossed edge, except in the four-crossing case where
the two strands are `0 ↔ 1` and `2 ↔ 3`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.CornerFlux.Contour

open AhlbergHoffman.A2.PartB.CornerFlux

/-- The edge `i` of a square is crossed by the level when its end bits differ. -/
def crossed (h : Fin 4 → Bool) (i : Fin 4) : Bool := h i != h (i + 1)

/-- The other edge on the same strand. -/
def partner (h : Fin 4 → Bool) (i : Fin 4) : Fin 4 :=
  if crossed h 0 && crossed h 1 && crossed h 2 && crossed h 3 then ![1, 0, 3, 2] i
  else if crossed h (i + 1) then i + 1
  else if crossed h (i + 2) then i + 2 else i + 3

theorem partner_partner : ∀ (h : Fin 4 → Bool) (i : Fin 4),
    crossed h i = true → partner h (partner h i) = i := by decide

/-- An incoming edge is paired with an outgoing one. -/
theorem outgoing_partner : ∀ (h : Fin 4 → Bool) (i : Fin 4),
    h i = false → h (i + 1) = true →
      h (partner h i) = true ∧ h (partner h i + 1) = false := by decide

/-- An outgoing edge is paired with an incoming one. -/
theorem incoming_partner : ∀ (h : Fin 4 → Bool) (i : Fin 4),
    h i = true → h (i + 1) = false →
      h (partner h i) = false ∧ h (partner h i + 1) = true := by decide

theorem crossed_of_incoming {h : Fin 4 → Bool} {i : Fin 4} (h1 : h i = false)
    (h2 : h (i + 1) = true) : crossed h i = true := by
  simp [crossed, h1, h2]

theorem crossed_of_outgoing {h : Fin 4 → Bool} {i : Fin 4} (h1 : h i = true)
    (h2 : h (i + 1) = false) : crossed h i = true := by
  simp [crossed, h1, h2]

/-- The unit step of the dual lattice through the edge `i` (down, right, up, left). -/
def step : Fin 4 → Vertex := ![(0, -1), (1, 0), (0, 1), (-1, 0)]

/-- The corners of the square with lower-left index `q`. -/
def corner (q : Vertex) : Fin 4 → Vertex :=
  fun k => q + ![(0, 0), (1, 0), (1, 1), (0, 1)] k

theorem step_add_two (i : Fin 4) : step (i + 2) = -step i := by
  fin_cases i <;> simp [step]

theorem corner_step_start (q : Vertex) (i : Fin 4) :
    corner q i = corner (q + step i) (i + 3) := by
  fin_cases i <;> simp [corner, step] <;> ext <;> simp

theorem corner_step_end (q : Vertex) (i : Fin 4) :
    corner q (i + 1) = corner (q + step i) (i + 2) := by
  fin_cases i <;> simp [corner, step] <;> ext <;> simp

end AhlbergHoffman.A2.PartB.CornerFlux.Contour
