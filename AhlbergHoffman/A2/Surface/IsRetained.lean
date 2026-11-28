/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Retained ends

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124: "Let `𝒪_J`
denote the open interval of global ends strictly between `G_a` and `G_b` in counterclockwise
planar order, and let `E_*` denote all remaining global ends (including `G_a` and `G_b`). A ray is
*interior* if its end belongs to some `𝒪_J`." See `docs/A2-SURFACE.md`.

`G r` is a version of the canonical family `G_r`; the theorems using `IsRetained` assume this for
the endpoints of every component. The canonical ray compared with `g` is the one from the root
`g 0` of `g` (all rays of a canonical family coalesce, so they represent one end).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The ray `g` is *retained* (its end is in `E_*`, A2-final 124): for no component `J = (a, b)` of
`𝒮 \ D` does the end of `g` lie strictly between those of `G_a` and `G_b` in counterclockwise
order. -/
def IsRetained (D : Set (Plane →L[ℝ] ℝ)) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  ∀ a b : Plane →L[ℝ] ℝ, IsGap D a b → ¬ EndsCCW (G a ω (g 0)) g (G b ω (g 0))

end AhlbergHoffman.A2
