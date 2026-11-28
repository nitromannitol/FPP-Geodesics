/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.Defs

/-!
# Primitive normals and general-normal strips

Strips bounded by hyperplanes normal to a primitive integer vector `ξ ∈ ℤ² \ {0}`,
`D^ξ := {z ∈ ℤ² : A ≤ ξ·z ≤ C}` with `A = ξ·u`, `C = ξ·v`, and `η := Rot ξ = (−ξ₂, ξ₁)`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The integer dot product `ξ · z`. -/
def dotZ (ξ z : ℤ × ℤ) : ℤ :=
  ξ.1 * z.1 + ξ.2 * z.2

/-- `ξ` is a *primitive integer vector*: `gcd(ξ₁, ξ₂) = 1` (in particular `ξ ≠ 0`). -/
def IsPrimitiveVec (ξ : ℤ × ℤ) : Prop :=
  Int.gcd ξ.1 ξ.2 = 1

/-- The quarter turn `Rot ξ = (−ξ₂, ξ₁)` of an integer vector. -/
def rotZ (ξ : ℤ × ℤ) : ℤ × ℤ :=
  (-ξ.2, ξ.1)

/-- The general-normal strip `D^ξ(u, v) = {z ∈ ℤ² : ξ·u ≤ ξ·z ≤ ξ·v}`. -/
def strip (ξ u v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {z | dotZ ξ u ≤ dotZ ξ z ∧ dotZ ξ z ≤ dotZ ξ v}

end AhlbergHoffman.A2
