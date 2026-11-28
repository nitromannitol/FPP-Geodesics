/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Surface.ArgCCW

/-!
# The counterclockwise order of supporting functionals

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 122:
"`𝒮 := ∂{r ∈ (ℝ²)* : r ≤ μ}` for the boundary of the dual unit ball, ordered counterclockwise by
outward normals". See `docs/LEAN-STATEMENTS.md`.

A functional `r` on the plane is `r(x) = ⟨n_r, x⟩` with normal `n_r = (r(e₁), r(e₂))`; for a
supporting functional `n_r` is the outward normal of the supporting line `{r = 1}`. Three
functionals are in counterclockwise order when their normals are (`ArgCCW`).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- Strict counterclockwise cyclic order of functionals by their normals `n_r = (r(e₁), r(e₂))`
(A2-final 122); `r₂` lies strictly counterclockwise between `r₁` and `r₃`. -/
def SlopeCCW (r₁ r₂ r₃ : Plane →L[ℝ] ℝ) : Prop :=
  ArgCCW ⟨r₁ (toPlane (1, 0)), r₁ (toPlane (0, 1))⟩ ⟨r₂ (toPlane (1, 0)), r₂ (toPlane (0, 1))⟩
    ⟨r₃ (toPlane (1, 0)), r₃ (toPlane (0, 1))⟩

end AhlbergHoffman.A2
