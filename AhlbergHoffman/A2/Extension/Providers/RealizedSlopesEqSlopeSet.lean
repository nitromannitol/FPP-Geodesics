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
public import AhlbergHoffman.A2.PartA
public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartD

/-!
# Proof of `AhlbergHoffman.A2.realized_slopes_eq_slopeSet`

For each component `J = (a, b)` of `𝒮 \ D`, either no ray of `𝒪_J` is Busemann-linear, or all are
linear to one `r_J` strictly between `a` and `b` (`PartA.gap_linear_dichotomy`), and then `𝒪_J` is
almost surely empty (`PartD.gap_empty_of_forall_busemannLinearTo`); there are countably many
components. The realized set `C ⊇ D` of `PartA.exists_realized_slope_set` is then `D`: a ray
realizing `r ∈ C \ D` is either retained, and then linear to its label in `D`, or interior, and
then not linear.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Extension.Providers.RealizedSlopesEqSlopeSet

/-- **The realized slopes are `D`** (Theorem 2.6 of Ahlberg and Hoffman under A2). Under A2,
almost surely, at every root `x`, the slopes of the Busemann-linear rays from `x` form exactly the
slope set `D`; and for the canonical families `G_a, G_b` at the endpoints of the components
`J = (a, b)` of `𝒮 \ D`, almost surely no ray at any root whose end lies strictly between those of
`G_a` and `G_b` (a ray of `𝒪_J`) is Busemann-linear. -/
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r :=
  by
  classical
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  -- the second clause, for every choice of canonical families at the endpoints of the gaps
  have hsecond : ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
      ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
          ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r := by
    intro G hG
    have hgap : ∀ ab ∈ {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) ab.1 ab.2},
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G ab.1 ω x) g (G ab.2 ω x) →
          ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r := by
      rintro ⟨a, b⟩ hab
      rcases PartA.gap_linear_dichotomy P hP μ hμ hab with h1 | ⟨rJ, hrJ, harb, h2⟩
      · exact h1 G (hG a b hab).1 (hG a b hab).2
      · have hempty := PartD.gap_empty_of_forall_busemannLinearTo P hP hab (hG a b hab).1 (hG a b hab).2
          μ hμ hrJ harb (h2 G (hG a b hab).1 (hG a b hab).2)
        filter_upwards [hempty] with ω hω x g hg hE
        exact absurd hE (hω x g hg)
    have hall := (MeasureTheory.ae_ball_iff (PartA.countable_isGap P hP)).2 hgap
    filter_upwards [hall] with ω hω a b hab
    exact hω (a, b) hab
  refine ⟨?_, hsecond⟩
  -- the first clause: the realized set `C` equals `D`
  obtain ⟨C, hDC, -, -, hCae, -⟩ := PartA.exists_realized_slope_set P hP μ hμ
  obtain ⟨Q, G0, hQ, hG0⟩ := PartA.exists_labelSkeleton_canonical P hP
  have hCD : C ⊆ slopeSet P := by
    intro r hrC
    by_contra hrD
    have hs := hsecond G0 fun a b hab => ⟨hG0 a hab.1, hG0 b hab.2.1⟩
    have hret := PartA.ae_retained_linear_to_label P hP Q hQ G0 fun q hq => hG0 q (hQ.1 hq)
    obtain ⟨ω, hC, hs, hret⟩ := (hCae.and (hs.and hret)).exists
    have hr0 : r ∈ {r | ∃ g ∈ rays ω 0, BusemannLinearTo ω g r} := (hC 0).symm ▸ hrC
    obtain ⟨g, hg, hgr⟩ := hr0
    by_cases hR : IsRetained (slopeSet P) G0 ω g
    · obtain ⟨ℓ, hℓ, hgℓ⟩ := hret 0 g hg hR
      exact hrD ((PartA.busemannLinearTo_unique hgr hgℓ).symm ▸ hℓ)
    · simp only [IsRetained, not_forall, not_not] at hR
      obtain ⟨a, b, hab, hE⟩ := hR
      rw [hg.1] at hE
      exact hs a b hab 0 g hg hE r hgr
  filter_upwards [hCae] with ω h x
  rw [h x]
  exact Set.Subset.antisymm hCD hDC

end AhlbergHoffman.A2.Extension.Providers.RealizedSlopesEqSlopeSet
