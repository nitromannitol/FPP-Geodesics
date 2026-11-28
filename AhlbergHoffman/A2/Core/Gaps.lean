/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# Empty complementary end intervals

Let `𝒪_J` denote the open interval of global ends strictly between `G_a` and `G_b` in counterclockwise
planar order. By the gap theorem for end intervals, `𝒪_J` is either empty at all roots or infinite at every root.

`GapEmpty P a b`: for the canonical families `G_a`, `G_b`, almost surely no ray from any root has its end
strictly counterclockwise between those of `G_a` and `G_b` (the rays of `𝒪_J` are read as in `IsRetained`
and `gap_direction_profile`: a ray `g` from `x` with `EndsCCW (G_a(x), g, G_b(x))`). Versions
of `G_a`, `G_b` agree almost surely at all roots (uniqueness of canonical families), so the existential over versions is the
same as the universal one.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- The complementary end interval `𝒪_J`, `J = (a, b)`, is empty: for versions of the
canonical families `G_a`, `G_b`, almost surely no ray from any root lies strictly counterclockwise between
them. -/
def GapEmpty (P : Measure Config) (a b : Plane →L[ℝ] ℝ) : Prop :=
  ∃ Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P Ga a ∧ IsCanonicalFamily P Gb b ∧
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)

end AhlbergHoffman.A2
