-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Providers.MonotoneLimit

/-!
# Theorem A (iv): monotone limits of canonical families

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 165: "For each
prescribed deterministic monotone sequence `r_n ∈ D` converging to `r` in a circular chart,
`r ∈ D`, and almost surely `G_{r_n}(x) → G_r(x)` in finite prefixes at every root `x ∈ ℤ²`, with
`B_{r_n}(x,y) = B_r(x,y)` eventually for each fixed pair `x,y ∈ ℤ²`", and line 167 (the events are
for the specified sequence). Prefix convergence: line 114. See `docs/A2-SURFACE.md`.

Monotone in a circular chart: each `r_{n+1}` lies on the closed counterclockwise arc from `r_n` to
`r` (or each on the closed clockwise arc). Prefix convergence is convergence in the product
topology of `ℕ → ℤ × ℤ`. `B_{r_n}` is the Busemann function of the rays of `G_{r_n}`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2

/-- **Theorem A (iv)** (A2-final 165, 167). Under A2, if `r_n ∈ D` is monotone in a circular chart
and converges to `r`, then `r ∈ D`, and for canonical families `G_{r_n}`, `G_r`, almost surely
`G_{r_n}(x) → G_r(x)` in finite prefixes at every root and `B_{r_n}(x, y) = B_r(x, y)` for all
large `n`, for every pair `x, y`. -/
theorem canonicalFamily_monotone_limit (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ)
    (hs : ∀ n, s n ∈ slopeSet P)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) :
    r ∈ slopeSet P ∧
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.MonotoneLimit.canonicalFamily_monotone_limit P hP s r hs hmono hlim
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
