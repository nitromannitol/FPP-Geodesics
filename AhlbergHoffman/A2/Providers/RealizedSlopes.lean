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
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.realized_slopes`

From `PartA.exists_realized_slope_set` (the set `C`), `PartA.gap_linear_dichotomy` (the dichotomy
on each gap) and `PartA.ae_fixed_slope_unique` (uniqueness at a fixed slope).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.RealizedSlopes

/-- **Realized slopes.** Under A2 there is a deterministic compact `C` with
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
  by
    obtain ⟨C, hDC, hCS, hCc, hreal, hiso⟩ := PartA.exists_realized_slope_set P hP μ hμ
    exact ⟨C, hDC, hCS, hCc, hreal, fun _ _ hab => PartA.gap_linear_dichotomy P hP μ hμ hab, hiso,
      fun _ _ hG => PartA.ae_fixed_slope_unique P hP hG⟩

end AhlbergHoffman.A2.Providers.RealizedSlopes
