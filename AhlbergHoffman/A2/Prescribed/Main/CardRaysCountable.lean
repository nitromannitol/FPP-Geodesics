/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Realization
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique

/-!
# Proof of `AhlbergHoffman.A2.card_rays_of_countable`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/CardRaysCountable.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 10.1, second case**. Under A2, if `D` is countable and almost
surely every complementary end interval `𝒪_J` is empty, then almost surely every root has exactly
`|D|` rays. -/
theorem card_rays_of_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : (slopeSet P).Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (_hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b)
    (_hempty : ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.mk (slopeSet P) :=
  by
  classical
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hDeq := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  -- a canonical family at every slope
  let F : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
    if h : r ∈ slopeSet P then Classical.choose h else fun _ x _ => x
  have hF : ∀ r ∈ slopeSet P, IsCanonicalFamily P (F r) r := by
    intro r hr
    simpa [F, hr] using Classical.choose_spec hr
  have huniq : ∀ r ∈ slopeSet P, ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      BusemannLinearTo ω g r → g = F r ω v := fun r hr =>
    Prescribed.fixed_slope_uniqueness_extreme P hP μ hμ r (hDeq ▸ hr) (F r) (hF r hr)
  filter_upwards [(ae_ball_iff hD).2 huniq, Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ,
    Prescribed.ae_realized_eq_extremeSlopes P hP μ hμ] with ω hu hlin hreal x
  -- the slope of a ray
  have hex : ∀ g : rays ω x, ∃ ρ, ρ ∈ slopeSet P ∧ BusemannLinearTo ω g.1 ρ := fun g => by
    obtain ⟨ρ, hρE, hρ, -⟩ := hlin x g.1 g.2
    exact ⟨ρ, hDeq ▸ hρE, hρ⟩
  let f : rays ω x → slopeSet P := fun g => ⟨Classical.choose (hex g), (Classical.choose_spec (hex g)).1⟩
  have hf : ∀ g, BusemannLinearTo ω g.1 (f g).1 := fun g => (Classical.choose_spec (hex g)).2
  have hinj : Function.Injective f := by
    intro g h hgh
    have h1 := hu (f g).1 (f g).2 x g.1 g.2 (hf g)
    have h2 := hu (f h).1 (f h).2 x h.1 h.2 (hf h)
    rw [hgh] at h1
    exact Subtype.ext (h1.trans h2.symm)
  have hsurj : Function.Surjective f := by
    rintro ⟨r, hr⟩
    have hr' : r ∈ {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} := by
      rw [hreal x]
      exact hDeq ▸ hr
    obtain ⟨g, hg, hgr⟩ := hr'
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    exact Prescribed.busemannLinearTo_unique ω g _ r (hf ⟨g, hg⟩) hgr
  exact Cardinal.mk_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

end AhlbergHoffman.A2.Prescribed.Main
