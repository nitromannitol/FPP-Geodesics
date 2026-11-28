/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Counterclockwise cyclic order of directions

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 122 (`𝒮` "ordered
counterclockwise by outward normals") and lines 374 and 381 (the counterclockwise planar circular
order of global ends: their tails "exit `∂K` in a cyclic counterclockwise order"). See
`docs/LEAN-STATEMENTS.md`.

Three nonzero points of the plane, written as complex numbers, are in strict counterclockwise
cyclic order around `0` when their arguments (read in `(-π, π]`) increase cyclically. Both orders
of the surface (`SlopeCCW` on functionals, `EndsCCW` on ends) are this order applied to points.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The nonzero complex numbers `z₁, z₂, z₃` are in strict counterclockwise cyclic order around
`0`: their arguments increase cyclically (A2-final 122, 374, 381). -/
def ArgCCW (z₁ z₂ z₃ : ℂ) : Prop :=
  z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₃ ≠ 0 ∧
    ((z₁.arg < z₂.arg ∧ z₂.arg < z₃.arg) ∨ (z₂.arg < z₃.arg ∧ z₃.arg < z₁.arg) ∨
      (z₃.arg < z₁.arg ∧ z₁.arg < z₂.arg))

end AhlbergHoffman.A2
