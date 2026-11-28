-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Extension.Providers.RealizedSlopesEqSlopeSet

/-!
# Theorem 1.1 (i) of A2E-final: the realized slopes are the slope set (`C = D`)

A2 extension (A2-E) frozen root E1 (DRAFT). Source: A2E-final (`sources/a2e/proof.tex`) line 143,
Theorem 1.1 (i): "On one translation-invariant full-probability event, simultaneously at every root
`x ∈ ℤ²`, the set `C` of asymptotic slopes of Busemann-linear geodesic rays from `x` equals the
deterministic compact `D₄`-symmetric set `D` of Theorem A. In particular, no nonempty corner end
interval `𝒪_J` contains any Busemann-linear ray." Definitions: lines 117–127. See
`docs/A2E-SURFACE.md`.

With the A2 roots (Theorem A (ii), Theorem C, fixed-slope uniqueness) this gives every assertion of
AH Theorem 2.6 under A2 (Theorem 1.1 (ii) of the source).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 1.1 (i), `C = D`** (A2E-final 143). Under A2, almost surely, at every root `x`, the
slopes of the Busemann-linear rays from `x` form exactly the slope set `D`; and for the canonical
families `G_a, G_b` at the endpoints of the components `J = (a, b)` of `𝒮 \ D`, almost surely no
ray at any root whose end lies strictly between those of `G_a` and `G_b` (a ray of `𝒪_J`) is
Busemann-linear. -/
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Extension.Providers.RealizedSlopesEqSlopeSet.realized_slopes_eq_slopeSet P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
