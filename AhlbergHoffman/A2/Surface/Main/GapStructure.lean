-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Providers.GapStructure

/-!
# Theorem B (ii): complementary end intervals

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 172 and
179–183: "On one translation-invariant event of `P`-probability one, simultaneously at every root
in `ℤ²`: ... (ii) Each complementary end interval `𝒪_J` (`J = (a,b) ⊂ int I_{p_J}`) is either
empty at all roots or infinite at every root. When nonempty, every ray in `𝒪_J` has genuine corner
direction `p_J/|p_J|`; setting `Δ_J := b - a`, the affine interpolants of `B_g(0,z)/n` at `z/n`
(`z ∈ ℤ²`) are locally uniformly precompact, and every subsequential local uniform limit has the
form `q(z) = a(z) + f(Δ_J(z))`, `f(0) = 0`, `f` nondecreasing and `1`-Lipschitz on `ℝ`." Genuine
direction: line 120; `𝒪_J`: line 124. See `docs/A2-SURFACE.md`.

`p_J` is any `p ∈ ∂B` with `J ⊆ I_p` (it is unique; Theorem A (ii) gives one). Local uniform
convergence of the affine interpolants of `z ↦ B_g(0, z)/n` to a continuous `q` is written on the
lattice: `sup_{|z| ≤ Rn} |B_g(0, z)/n - q(z/n)| → 0` for every `R`. This is equivalent for any
triangulation by triangles of bounded size, and precompactness becomes: every sequence of scales
`n_k → ∞` has a subsequence along which this holds for some continuous `q`.
-/

@[expose] public section

open MeasureTheory Filter

namespace AhlbergHoffman.A2

/-- **Theorem B (ii)** (A2-final 172, 179–183). Under A2, for canonical families `G a`, `G b` at the
endpoints of every component `J = (a, b)` of `𝒮 \ D`, almost surely, for every `J`: `𝒪_J` is empty
at every root or infinite at every root; and for `p_J ∈ ∂B` with `J ⊆ I_{p_J}`, every ray `g` in
`𝒪_J` has `Dir(g) = {p_J/|p_J|}`, and the rescalings `z ↦ B_g(0, z)/n` are locally uniformly
precompact with every subsequential limit of the form `a(z) + f((b - a)(z))`, `f(0) = 0`, `f`
nondecreasing and `1`-Lipschitz. -/
theorem gap_direction_profile (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ((∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (G a ω x) g (G b ω x)}.Infinite) ∧
      ∀ p : Plane, μ.1 p = 1 → (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
          dir g = {‖p‖⁻¹ • p} ∧ ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
            (∀ n : ℕ → ℕ, StrictMono n → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : Plane → ℝ,
              Continuous q ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ,
                ‖toPlane z‖ ≤ R * n (φ k) →
                  |B 0 z / n (φ k) - q ((n (φ k) : ℝ)⁻¹ • toPlane z)| ≤ ε) ∧
            ∀ n : ℕ → ℕ, StrictMono n → ∀ q : Plane → ℝ, Continuous q →
              (∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ R * n k →
                |B 0 z / n k - q ((n k : ℝ)⁻¹ • toPlane z)| ≤ ε) →
              ∃ f : ℝ → ℝ, f 0 = 0 ∧ Monotone f ∧ LipschitzWith 1 f ∧
                ∀ w : Plane, q w = a w + f (b w - a w) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.GapStructure.gap_direction_profile P hP μ hμ G hG
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
