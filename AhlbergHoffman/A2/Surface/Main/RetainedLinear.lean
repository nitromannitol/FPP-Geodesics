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
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsLabelSkeleton
public import AhlbergHoffman.A2.Surface.IsRetained
public import AhlbergHoffman.A2.Surface.IsLabel
public import AhlbergHoffman.A2.Providers.RetainedLinear

/-!
# Theorem B (i): uniform Busemann linearity of retained rays

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 172–178:
"On one translation-invariant event of `P`-probability one, simultaneously at every root in `ℤ²`:
(i) Every ray in `E_*` (outside all open intervals `𝒪_J`) is Busemann-linear to its label
`ℓ(g) ∈ D`, uniformly over rays: for each fixed test root `x ∈ ℤ²`,
`lim_{N→∞} sup_{g ∈ E_*, |z| ≥ N} |B_g(x,x+z) - ℓ(g)(z)| / |z| = 0`, and every `r ∈ D` is
realized at every root by a ray in `E_*`." Retained rays, the skeleton `Q` and labels: line 124
(and line 509, "every retained ray has a unique label"). See `docs/A2-SURFACE.md`.

The label is not a chosen function: the first conjunct states that every retained ray has exactly
one label, and the second bounds `B_g` against every label of `g`. The canonical families `G q`,
`q ∈ Q`, are any versions; `Q` contains every endpoint of every component of `𝒮 \ D`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem B (i)** (A2-final 172–178). Under A2, for a label skeleton `Q` and canonical families
`G q` (`q ∈ Q`), almost surely: every retained ray has a unique label; for each test root `x`,
`|B_g(x, x + z) - ℓ(g)(z)| ≤ ε |z|` for `|z| ≥ N(ε)` uniformly over all retained rays `g`; and
every `r ∈ D` is realized at every root by a retained ray Busemann-linear to `r`. -/
theorem retained_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P,
      (∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, IsRetained (slopeSet P) G ω g →
        ∃! r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r) ∧
      (∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
        IsRetained (slopeSet P) G ω g → ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
          ∀ r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r → ∀ z : ℤ × ℤ,
            N ≤ ‖toPlane z‖ → |B x (x + z) - r (toPlane z)| ≤ ε * ‖toPlane z‖) ∧
      ∀ r ∈ slopeSet P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, IsRetained (slopeSet P) G ω g ∧
        BusemannLinearTo ω g r :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.RetainedLinear.retained_busemann_linear P hP Q hQ G hG
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
