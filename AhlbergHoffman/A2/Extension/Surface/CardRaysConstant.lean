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
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Extension.Providers.CardRaysConstant

/-!
# Theorem 1.2 of A2E-final: one deterministic ray cardinality at every root

A2 extension (A2-E) frozen root E2 (DRAFT). Source: A2E-final (`sources/a2e/proof.tex`) lines
160–166, Theorem 1.2: "There exists a deterministic cardinal
`κ ∈ {4m : m ∈ ℕ, m ≥ 1} ∪ {ℵ₀, 2^{ℵ₀}}` such that `P`-almost surely, simultaneously at every vertex
`x ∈ ℤ²`, the set `ℛ_x(ω)` of geodesic rays starting at `x` has cardinality `κ`. Specifically:
`κ = 2^{ℵ₀}` whenever `D` is uncountable; `κ = |D| ∈ {4m : m ≥ 1} ∪ {ℵ₀}` whenever `D` is countable
and every `𝒪_J` is empty; and `κ ∈ {ℵ₀, 2^{ℵ₀}}` (deterministically constant across `Ω` and across
all `x ∈ ℤ²`) whenever `D` is countable and some `𝒪_J` is nonempty." Definitions: lines 117 and
127. See `docs/A2E-SURFACE.md`.

This is AH Theorem 2.4 under A2 in its simultaneous form (the frozen A1 `ah_2_4` asserts constancy
at the root `0` only). "Every `𝒪_J` is empty" is the hypothesis of the A2 root
`card_rays_of_countable`: for the given versions `G a`, `G b` of the canonical families at the
endpoints of the components, almost surely no ray at any root has its end strictly between theirs.
"Some `𝒪_J` is nonempty" is its negation.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 1.2, constant ray cardinality** (A2E-final 160–166; AH Theorem 2.4 under A2). Under
A2 there is a deterministic cardinal `κ`, a positive multiple of `4`, `ℵ₀` or `2^{ℵ₀}`, such that
almost surely every root has exactly `κ` rays. Moreover `κ = 2^{ℵ₀}` if `D` is uncountable; and if
`D` is countable, then `κ = |D|` when almost surely every complementary end interval `𝒪_J` is
empty, and `κ ∈ {ℵ₀, 2^{ℵ₀}}` otherwise. -/
theorem exists_card_rays_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ κ : Cardinal,
      ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧
        (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) ∧
        (¬ (slopeSet P).Countable → κ = Cardinal.continuum) ∧
        ((slopeSet P).Countable →
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
              IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
            ((∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.mk (slopeSet P)) ∧
            (¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Extension.Providers.CardRaysConstant.exists_card_rays_eq P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
