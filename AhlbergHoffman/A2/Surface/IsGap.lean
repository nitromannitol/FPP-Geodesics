/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.SlopeCCW

/-!
# Complementary components of the slope set

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124 ("Each
connected component `J = (a,b)` of `𝒮 \ D` is an open subarc of `int I_{p_J}`") and line 163
(Theorem A (ii)). See `docs/LEAN-STATEMENTS.md`.

A component of the complement of the closed set `D` in the circle `𝒮` is an open arc whose two
endpoints lie in `D`; it is presented by its endpoints `a, b`, listed counterclockwise.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `J = (a, b)` is a *component of `𝒮 \ D`* (A2-final 124, 163): `a ≠ b` are points of `D` and no
point of `D` lies strictly counterclockwise between `a` and `b`; `J` is the open counterclockwise
arc from `a` to `b`. -/
def IsGap (D : Set (Plane →L[ℝ] ℝ)) (a b : Plane →L[ℝ] ℝ) : Prop :=
  a ∈ D ∧ b ∈ D ∧ a ≠ b ∧ ∀ r ∈ D, ¬ SlopeCCW a r b

end AhlbergHoffman.A2
