/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.card_rays_of_not_countable`

Almost surely every root has at least `|D|` rays (`PartA.ae_card_slopeSet_le`) and at most `𝔠`
(`PartA.card_rays_le_continuum`), and `|D| = 𝔠` when `D` is uncountable
(`PartA.card_slopeSet_of_not_countable`).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.CardRaysUncountable

/-- **The number of rays when `D` is uncountable.** Under A2, if `D` is uncountable, then
almost surely every root has continuum many rays. -/
theorem card_rays_of_not_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : ¬ (slopeSet P).Countable) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum :=
  by
    filter_upwards [PartA.ae_card_slopeSet_le P hP] with ω hω x
    refine le_antisymm (PartA.card_rays_le_continuum ω x) ?_
    rw [← PartA.card_slopeSet_of_not_countable P hP hD]
    exact hω x

end AhlbergHoffman.A2.Providers.CardRaysUncountable
