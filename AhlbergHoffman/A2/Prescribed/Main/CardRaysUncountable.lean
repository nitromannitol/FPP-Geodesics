/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CardUncountable
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Realization
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Proof of `AhlbergHoffman.A2.card_rays_of_not_countable`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/CardRaysUncountable.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 10.1, first case**. Under A2, if `D` is uncountable, then
almost surely every root has continuum many rays. -/
theorem card_rays_of_not_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : ¬ (slopeSet P).Countable) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum :=
  by
  classical
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hDeq := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  have hcard : Cardinal.mk (extremeSlopes μ) = Cardinal.continuum :=
    Prescribed.card_extremeSlopes_of_not_countable μ (hDeq ▸ hD)
  filter_upwards [Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ,
    Prescribed.ae_realized_eq_extremeSlopes P hP μ hμ] with ω hlin hreal x
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk (rays ω x) ≤ Cardinal.mk (ℕ → ℤ × ℤ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := by
        rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 (ℤ × ℤ), Cardinal.mk_nat,
          Cardinal.aleph0_power_aleph0]
  · have hex : ∀ g : rays ω x, ∃ ρ, ρ ∈ extremeSlopes μ ∧ BusemannLinearTo ω g.1 ρ := fun g => by
      obtain ⟨ρ, hρE, hρ, -⟩ := hlin x g.1 g.2
      exact ⟨ρ, hρE, hρ⟩
    let f : rays ω x → extremeSlopes μ := fun g =>
      ⟨Classical.choose (hex g), (Classical.choose_spec (hex g)).1⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨r, hr⟩
      have hr' : r ∈ {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} := by
        rw [hreal x]
        exact hr
      obtain ⟨g, hg, hgr⟩ := hr'
      exact ⟨⟨g, hg⟩, Subtype.ext (Prescribed.busemannLinearTo_unique ω g _ r
        (Classical.choose_spec (hex ⟨g, hg⟩)).2 hgr)⟩
    rw [← hcard]
    exact Cardinal.mk_le_of_surjective hsurj

end AhlbergHoffman.A2.Prescribed.Main
