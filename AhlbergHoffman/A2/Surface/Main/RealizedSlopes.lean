-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Providers.RealizedSlopes

/-!
# Theorem C: realized linear slopes

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 186–189:
"Under A2 there exists a deterministic compact set `C ⊃ D` in `𝒮` such that, on one invariant
full-probability event, the set of slopes of Busemann-linear rays from `x` equals `C` at every
`x ∈ ℤ²`. Each nonempty `𝒪_J` either contains no Busemann-linear ray or consists entirely of rays
linear to a single deterministic slope `r_J ∈ (a,b)`; thus `C \ D` has at most one point per
component `J`, each isolated in `C`. Moreover, for each fixed deterministic `r ∈ D`, almost surely
at every root `x ∈ ℤ²`, `G_r(x)` is the unique ray from `x` linear to `r` (Theorem 6.1)." See
`docs/A2-SURFACE.md`.

`C` and every `r_J` are deterministic: they are chosen before the canonical families (any versions)
and before the almost sure event. The alternative for each `J` is deterministic as well; for an
empty `𝒪_J` both alternatives hold.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem C** (A2-final 186–189). Under A2 there is a deterministic compact `C` with
`D ⊆ C ⊆ 𝒮` such that almost surely the slopes of the Busemann-linear rays from every root form
`C`; for each component `J = (a, b)` of `𝒮 \ D`, either no ray of `𝒪_J` is Busemann-linear or all
are linear to one deterministic `r_J ∈ (a, b)`; each point of `C \ D` lies in a component `J`, is
the only point of `C` there, and is isolated in `C`; and for each `r ∈ D`, almost surely `G_r(x)` is
the unique ray from `x` linear to `r`, at every root `x`. -/
theorem realized_slopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting μ r} ∧ IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
        ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting μ rJ ∧ SlopeCCW a rJ b ∧
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
            ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
              BusemannLinearTo ω g rJ) ∧
      (∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r) ∧
      ∀ (r : Plane →L[ℝ] ℝ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G ω x) r ∧
          ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = G ω x :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.RealizedSlopes.realized_slopes P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
