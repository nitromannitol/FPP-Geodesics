/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import AhlbergHoffman.A2.Surface.ArgCCW
public import AhlbergHoffman.A2.Surface.IsLastVisit

/-!
# The counterclockwise order of global ends

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 114 (a *global
end* is a class of rays under coalescence) and Lemma 2.5, lines 374 and 381: "global ends have a
canonical counterclockwise planar circular order compatible with rooted geodesic trees", defined
there by "representatives of finitely many distinct ends intersect only inside a finite connected
core `K`; their remaining disjoint proper tails exit `∂K` in a cyclic counterclockwise order
preserved under enlarging `K`". See `docs/LEAN-STATEMENTS.md`.

The core is the box `K_n` for large `n`; the exit point of a path is its last visit to `K_n`, a
point of `∂K_n`, and points of `∂K_n` are ordered counterclockwise along `∂K_n` exactly when their
arguments are (`ArgCCW`). The order of ends is read off three representatives `g₁, g₂, g₃`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The ends of `g₁, g₂, g₃` are in strict counterclockwise cyclic order (A2-final 374, 381): for
all large `n`, the last visits of `g₁, g₂, g₃` to the box `K_n` exist and are in strict
counterclockwise cyclic order around `0`. -/
def EndsCCW (g₁ g₂ g₃ : ℕ → ℤ × ℤ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ k₁ k₂ k₃ : ℕ, IsLastVisit g₁ n k₁ ∧ IsLastVisit g₂ n k₂ ∧
    IsLastVisit g₃ n k₃ ∧
      ArgCCW ⟨((g₁ k₁).1 : ℝ), ((g₁ k₁).2 : ℝ)⟩ ⟨((g₂ k₂).1 : ℝ), ((g₂ k₂).2 : ℝ)⟩
        ⟨((g₃ k₃).1 : ℝ), ((g₃ k₃).2 : ℝ)⟩

end AhlbergHoffman.A2
