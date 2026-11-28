/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core

/-!
# Endpoint slopes: shared formula abbreviations

Coordinate formulas used by the helper lemmas of the proof of the endpoint slope proposition:
the normal and transverse coordinates for an integer normal `n`, the thickness of the cut (`0` for axial normals, `1`
for diagonal ones), the eight axial and diagonal normals, and "the path from `x` uses no edge of `F`".
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

/-- The normal coordinate `n · z`. -/
abbrev normalCoord (n z : ℤ × ℤ) : ℤ := n.1 * z.1 + n.2 * z.2

/-- The transverse coordinate `Rot(n) · z`. -/
abbrev transverseCoord (n z : ℤ × ℤ) : ℤ := -n.2 * z.1 + n.1 * z.2

/-- The thickness of a cut: `0` for an axial normal, `1` for a diagonal one (staircase cuts). -/
abbrev cutThickness (n : ℤ × ℤ) : ℤ := if n.1 = 0 ∨ n.2 = 0 then 0 else 1

/-- The four axial and four diagonal integer normals. -/
abbrev eightNormals : Set (ℤ × ℤ) :=
  {(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- The path `f x` uses no edge of `F`. -/
abbrev avoidsEdges (f : ℤ × ℤ → ℕ → ℤ × ℤ) (F : Finset Edge) (x : ℤ × ℤ) : Prop :=
  ∀ k : ℕ, ∀ e ∈ F, s(f x k, f x (k + 1)) ≠ (e : Sym2 (ℤ × ℤ))

end AhlbergHoffman.A2.PartA
