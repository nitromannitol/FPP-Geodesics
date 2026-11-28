/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.GapEmpty
public import AhlbergHoffman.Statements.IsBusemann

/-!
# Proof of `AhlbergHoffman.A2.gap_direction_profile`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/GapStructure.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem B (ii)**. Under A2, for canonical families `G a`, `G b` at the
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
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  simp only [hD] at hG ⊢
  filter_upwards [Prescribed.gap_end_intervals_empty_extreme P hP μ hμ G hG] with ω hω a b hab
  exact ⟨Or.inl (hω a b hab), fun p _ _ x g hg hccw => absurd hccw (hω a b hab x g hg)⟩

end AhlbergHoffman.A2.Prescribed.Main
