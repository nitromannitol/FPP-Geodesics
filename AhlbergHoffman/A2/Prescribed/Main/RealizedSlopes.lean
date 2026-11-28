/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Realization
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.GapEmpty
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope

/-!
# Proof of `AhlbergHoffman.A2.realized_slopes`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/RealizedSlopes.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem C**. Under A2 there is a deterministic compact `C` with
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
  classical
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  refine ⟨slopeSet P, subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact Prescribed.isSupporting_of_mem_extremeSlopes μ r (hD ▸ hr)
  · rw [hD]
    exact Prescribed.isCompact_extremeSlopes μ
  · rw [hD]
    exact Prescribed.ae_realized_eq_extremeSlopes P hP μ hμ
  · intro a b hab
    refine Or.inl fun G hGa hGb => ?_
    -- a family canonical at every gap endpoint, equal to `G` at `a` and `b`
    let G' : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun c =>
      if c = a then G a else if c = b then G b else
        if h : c ∈ slopeSet P then Classical.choose h else G a
    have hG'c : ∀ c ∈ slopeSet P, IsCanonicalFamily P (G' c) c := by
      intro c hc
      by_cases hca : c = a
      · subst hca; simpa [G'] using hGa
      by_cases hcb : c = b
      · subst hcb; simpa [G', hca] using hGb
      simpa [G', hca, hcb, hc] using Classical.choose_spec hc
    have hG' : ∀ c d : Plane →L[ℝ] ℝ, IsGap (extremeSlopes μ) c d →
        IsCanonicalFamily P (G' c) c ∧ IsCanonicalFamily P (G' d) d := fun c d hcd =>
      ⟨hG'c c (hD ▸ hcd.1), hG'c d (hD ▸ hcd.2.1)⟩
    have hab' : IsGap (extremeSlopes μ) a b := hD ▸ hab
    have hba : b ≠ a := fun h => hab.2.2.1 h.symm
    filter_upwards [Prescribed.gap_end_intervals_empty_extreme P hP μ hμ G' hG'] with ω hω x g hg hccw r
    have := hω a b hab' x g hg
    simp only [G', ite_eq_left rfl, ite_eq_right hba] at this
    exact absurd hccw this
  · intro r _ hr
    exact absurd ‹r ∈ slopeSet P› hr
  · intro r G hG
    have hr := mem_extremeSlopes_of_isCanonicalFamily P hP μ hμ hG
    filter_upwards [Prescribed.isCanonicalFamily_busemannLinearTo P G r hG,
      Prescribed.fixed_slope_uniqueness_extreme P hP μ hμ r hr G hG] with ω h16 h7 x
    exact ⟨h16 x, fun g hg hlin => h7 x g hg hlin⟩

end AhlbergHoffman.A2.Prescribed.Main
