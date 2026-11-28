/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW

/-!
# Labels of retained ends

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124: "for
`g ∈ E_*`, its *label* `ℓ(g) ∈ D` is the unique `r ∈ D` with `G_q < g` for `q ∈ Q` clockwise of
`r` and `g < G_q` for `q ∈ Q` counterclockwise of `r` (cut at an exterior reference end)", and
line 509 (the cut is independent of the chart; every retained ray has a unique label). See
`docs/A2-SURFACE.md`.

`IsLabel D Q G ω g r` is the defining property of the label, written without a chart: whenever
`r` lies strictly counterclockwise between `q₁, q₂ ∈ Q`, the end of `g` lies strictly
counterclockwise between `G_{q₁}` and `G_{q₂}`. The label is the unique such `r`: for a retained
ray, two labels would be separated by points of `Q` on both arcs, or would bound a component of
`𝒮 \ D` whose endpoints lie in `Q` (and then `g ∈ 𝒪_J`); this uses the density of `Q` in `D` and
Theorem A (iii). Existence and uniqueness for retained rays are part of Theorem B (i)
(`retained_busemann_linear`), so no label function is chosen.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `r` has the defining property of the *label* of `g` for the skeleton `Q` and the canonical
families `G` (A2-final 124, 509): `r ∈ D`, and whenever `r` lies strictly counterclockwise between
`q₁, q₂ ∈ Q`, the end of `g` lies strictly counterclockwise between those of `G_{q₁}` and
`G_{q₂}`. -/
def IsLabel (D Q : Set (Plane →L[ℝ] ℝ)) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) (g : ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ) : Prop :=
  r ∈ D ∧ ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, SlopeCCW q₁ r q₂ → EndsCCW (G q₁ ω (g 0)) g (G q₂ ω (g 0))

end AhlbergHoffman.A2
