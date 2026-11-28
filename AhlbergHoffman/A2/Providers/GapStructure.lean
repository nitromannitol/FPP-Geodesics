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
public import AhlbergHoffman.A2.PartA
public import AhlbergHoffman.A2.PartB

/-!
# Proof of `AhlbergHoffman.A2.gap_direction_profile`

For each component, `PartB.ae_gap_empty_or_infinite` (empty or infinite), `PartB.ae_gap_dir_eq_corner`
(corner direction) and `PartB.ae_gap_profile` (profiles); on one event for the countably many
components (`PartA.countable_isGap`).
-/

public section

open MeasureTheory Filter

namespace AhlbergHoffman.A2.Providers.GapStructure

/-- **The structure of the gaps of `D`.** Under A2, for canonical families `G a`, `G b` at the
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
  by
    have hT := PartA.countable_isGap P hP
    have h : ∀ᵐ ω ∂P, ∀ ab ∈ {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) ab.1 ab.2},
        ((∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G ab.1 ω x) g (G ab.2 ω x)) ∨
          ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (G ab.1 ω x) g (G ab.2 ω x)}.Infinite) ∧
        (∀ p : Plane, μ.1 p = 1 →
          (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW ab.1 r ab.2 → r p = 1) →
            ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G ab.1 ω x) g (G ab.2 ω x) →
              dir g = {‖p‖⁻¹ • p}) ∧
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G ab.1 ω x) g (G ab.2 ω x) →
          ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
            (∀ n : ℕ → ℕ, StrictMono n → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : Plane → ℝ,
              Continuous q ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ,
                ‖toPlane z‖ ≤ R * n (φ k) →
                  |B 0 z / n (φ k) - q ((n (φ k) : ℝ)⁻¹ • toPlane z)| ≤ ε) ∧
            ∀ n : ℕ → ℕ, StrictMono n → ∀ q : Plane → ℝ, Continuous q →
              (∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ R * n k →
                |B 0 z / n k - q ((n k : ℝ)⁻¹ • toPlane z)| ≤ ε) →
              ∃ f : ℝ → ℝ, f 0 = 0 ∧ Monotone f ∧ LipschitzWith 1 f ∧
                ∀ w : Plane, q w = ab.1 w + f (ab.2 w - ab.1 w) := by
      rw [ae_ball_iff hT]
      intro ab hab
      obtain ⟨ha, hb⟩ := hG ab.1 ab.2 hab
      filter_upwards [PartB.ae_gap_empty_or_infinite P hP hab ha hb,
        PartB.ae_gap_dir_eq_corner P hP μ hμ hab ha hb, PartB.ae_gap_profile P hP hab ha hb]
        with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [h] with ω hω a b hab
    obtain ⟨h1, h2, h3⟩ := hω (a, b) hab
    exact ⟨h1, fun p hp hJ x g hg hgJ => ⟨h2 p hp hJ x g hg hgJ, h3 x g hg hgJ⟩⟩

end AhlbergHoffman.A2.Providers.GapStructure
