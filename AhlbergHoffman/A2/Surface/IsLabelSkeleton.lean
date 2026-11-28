/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Label skeletons

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124: "Fix a
countable dense set `Q ⊂ D` containing all endpoints of components of `𝒮 \ D` and four
`Rot`-symmetric reference slopes", and line 509. `Rot` is the quarter turn (line 80), the
shape-layer `planeRot`. See `docs/A2-SURFACE.md`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `Q` is a *label skeleton* for `D` (A2-final 124, 509): a countable dense subset of `D`
containing both endpoints of every component of `𝒮 \ D` and the four rotations
`q, q ∘ Rot, q ∘ Rot², q ∘ Rot³` of some reference slope `q`. -/
def IsLabelSkeleton (D Q : Set (Plane →L[ℝ] ℝ)) : Prop :=
  Q ⊆ D ∧ Q.Countable ∧ D ⊆ closure Q ∧ (∀ a b : Plane →L[ℝ] ℝ, IsGap D a b → a ∈ Q ∧ b ∈ Q) ∧
    ∃ q ∈ Q, ∀ k : ℕ, ∃ q' ∈ Q, ∀ x : Plane, q' x = q (planeRot^[k] x)

end AhlbergHoffman.A2
