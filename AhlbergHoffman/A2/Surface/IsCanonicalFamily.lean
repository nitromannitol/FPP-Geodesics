/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily

/-!
# Canonical families with a given slope

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) lines 124 and 500 (`D`
is "the set of asymptotic slopes of environmental coalescing families"), 162 ("For each fixed
`r ∈ D`, its canonical family `G_r` satisfies `B_r(0,z) = r(z) + o(|z|)` uniformly in `z`"), 120
(`B_g` *linear to `r`*: `B_g(0,z) = r(z) + o(|z|)` uniformly as `|z| → ∞`) and 365 (the
asymptotic slope of an environmental cocycle is deterministic). See `docs/LEAN-STATEMENTS.md`.

`IsCanonicalFamily P G r` says that `G` is a version of the canonical family `G_r`; Theorem A (i)
(`coalescingFamily_slope_bijection`) proves that any two versions agree almost surely at all roots.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- `G` is (a version of) the *canonical family* `G_r` (A2-final 124, 162): an environmental
coalescing family whose asymptotic slope is `r`, i.e. almost surely the Busemann function of its
rays satisfies `B(0, z) = r(z) + o(|z|)` uniformly as `|z| → ∞`. -/
def IsCanonicalFamily (P : Measure Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (r : Plane →L[ℝ] ℝ) : Prop :=
  IsCoalescingFamily P G ∧ ∀ᵐ ω ∂P, BusemannLinearTo ω (G ω 0) r

end AhlbergHoffman.A2
