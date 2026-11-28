/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Coalescence of paths

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`, pinned in
`sources/SOURCES.md`) line 114: "Two rays `g, h` *coalesce* when they have the same ordered tail
(`g_{i+k} = h_{j+k}` for some `i, j ≥ 0` and all `k ≥ 0`, ...)". See `docs/LEAN-STATEMENTS.md`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- Two paths `g, h` *coalesce*: they have the same ordered tail, `g (i + k) = h (j + k)` for some
`i, j` and all `k` (A2-final 114). -/
def Coalesce (g h : ℕ → ℤ × ℤ) : Prop :=
  ∃ i j : ℕ, ∀ k : ℕ, g (i + k) = h (j + k)

end AhlbergHoffman.A2
