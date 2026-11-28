/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# The slope set `D`

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 124 ("Let
`D ⊂ 𝒮` be the deterministic compact set of slopes of environmental coalescing families
constructed in Theorem A") and line 500 (proof of Theorem A: "Let `D ⊂ 𝒮` be the set of
asymptotic slopes of environmental coalescing families"). See `docs/LEAN-STATEMENTS.md`.

The literal set; that it lies in `𝒮`, is compact and `D₄`-symmetric is Theorem A
(`slopeSet_subset_isCompact_symmetric`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- The *slope set* `D` (A2-final 124, 500): the asymptotic slopes of the environmental coalescing
families. -/
def slopeSet (P : Measure Config) : Set (Plane →L[ℝ] ℝ) :=
  {r | ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r}

end AhlbergHoffman.A2
