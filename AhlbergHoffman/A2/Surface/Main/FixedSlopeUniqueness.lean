-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Providers.FixedSlopeUniqueness

/-!
# Theorem 6.1: fixed-slope uniqueness

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 739–741:
"For each fixed deterministic `r ∈ D`, `P`-almost surely every ray `g` from every root `v ∈ ℤ²`
satisfying `B_g(0,z) = r(z) + o(|z|)` uniformly as `|z| → ∞` equals `G_r(v)`. Any prescribed
countable subset of `D` shares one invariant full event." See `docs/A2-SURFACE.md`.

A countable set `S` of slopes with canonical families `G r` covers both sentences (`S = {r}` is the
first); `S ⊆ D` because each `r ∈ S` has the canonical family `G r`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 6.1, fixed-slope uniqueness** (A2-final 739–741). Under A2, for a countable set `S`
of slopes with canonical families `G r` (`r ∈ S`), almost surely every ray `g` from any root `v`
that is Busemann-linear to some `r ∈ S` equals `G_r(v)`. -/
theorem fixed_slope_uniqueness (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.FixedSlopeUniqueness.fixed_slope_uniqueness P hP S hS G hG
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
