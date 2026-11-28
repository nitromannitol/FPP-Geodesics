-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Providers.CardRaysUncountable

/-!
# Corollary 10.1, first case: uncountable slope set

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 1163–1165:
"If `D` is uncountable, almost surely every root has `2^{ℵ_0}` rays." See `docs/A2-SURFACE.md`. The
second case has its own hypotheses and is the separate anchor `card_rays_of_countable`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Corollary 10.1, first case** (A2-final 1163–1165). Under A2, if `D` is uncountable, then
almost surely every root has continuum many rays. -/
theorem card_rays_of_not_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : ¬ (slopeSet P).Countable) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.CardRaysUncountable.card_rays_of_not_countable P hP hD
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
