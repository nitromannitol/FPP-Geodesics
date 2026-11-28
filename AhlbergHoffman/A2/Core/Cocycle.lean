/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Additive cocycles, domination, recovery and tight successors

For an additive cocycle `b : ℤ² × ℤ² → ℝ` (`b(x, z) = b(x, y) + b(y, z)`), a neighbor `y ∼ x` is a
*tight successor* of `x` when `b(x, y) = ω_{x,y}`. An additive cocycle `b` is *dominated* if
`|b(x, y)| ≤ T(x, y)` for all `x, y`, and *recovering* if `min_{y∼x} (ω_{x,y} − b(x, y)) = 0` at every `x`.

Proved here, from the A1 development `R418.Rayb.Busemann`: the Busemann function of a path is an
additive dominated cocycle.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `b` is an *additive cocycle*: `b(x, z) = b(x, y) + b(y, z)`. -/
def IsCocycle (b : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  ∀ x y z : ℤ × ℤ, b x z = b x y + b y z

/-- `b` is *dominated*: `|b(x, y)| ≤ T(x, y)` for all `x, y`. -/
def IsDominated (ω : Config) (b : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  ∀ x y : ℤ × ℤ, |b x y| ≤ (passageTime ω x y : ℝ)

/-- `y` is a *tight successor* of `x` for `b`: `y ∼ x` and `b(x, y) = ω_{x,y}`. -/
def IsTightSuccessor (ω : Config) (b : ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : Prop :=
  ∃ h : grid.Adj x y, b x y = (ω ⟨s(x, y), h⟩ : ℝ)

/-- `b` is *recovering*: `min_{y ∼ x} (ω_{x,y} − b(x, y)) = 0` at every `x`, that is,
`b(x, y) ≤ ω_{x,y}` for every neighbor `y` of `x`, with equality for some neighbor. -/
def IsRecovering (ω : Config) (b : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  ∀ x : ℤ × ℤ, (∀ y (h : grid.Adj x y), b x y ≤ (ω ⟨s(x, y), h⟩ : ℝ)) ∧ ∃ y, IsTightSuccessor ω b x y

theorem isCocycle_of_isBusemann {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) : IsCocycle B :=
  fun x y z => R418.isBusemann_add h x y z

theorem isDominated_of_isBusemann {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) : IsDominated ω B :=
  fun x y => R418.isBusemann_abs_le h x y

end AhlbergHoffman.A2
