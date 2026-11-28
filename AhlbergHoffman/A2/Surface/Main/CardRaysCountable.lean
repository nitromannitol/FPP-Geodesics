-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Providers.CardRaysCountable

/-!
# Corollary 10.1, second case: countable slope set and empty complementary intervals

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 1163–1165:
"If `D` is countable and all `𝒪_J` are empty, almost surely every root has exactly `|D|` rays."
`𝒪_J`: line 124. See `docs/A2-SURFACE.md`.

The hypothesis "all `𝒪_J` are empty" is stated for the given versions `G a`, `G b` of the canonical
families at the endpoints of the components: almost surely no ray at any root has its end strictly
between theirs. Versions agree almost surely (Theorem A (i)), so this does not depend on them. By
Theorem B (ii) each `𝒪_J` is almost surely empty at every root or infinite at every root.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Corollary 10.1, second case** (A2-final 1163–1165). Under A2, if `D` is countable and almost
surely every complementary end interval `𝒪_J` is empty, then almost surely every root has exactly
`|D|` rays. -/
theorem card_rays_of_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : (slopeSet P).Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b)
    (hempty : ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.mk (slopeSet P) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.CardRaysCountable.card_rays_of_countable P hP hD G hG hempty
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
