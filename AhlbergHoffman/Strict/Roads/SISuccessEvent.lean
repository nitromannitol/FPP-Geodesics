/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RouteEvent
public import AhlbergHoffman.Strict.SI.Coupling

/-! # The measurable conditional saving event and its old-route consequence

A saving on the selected crossing
is passed to the old first route; the comparison route and its endpoints
are recomputed from unchanged records.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

local instance siSuccessCountablePath : Countable SIPath := countable_siPath
local instance siSuccessMeasurablePath : MeasurableSpace SIPath := ⊤

theorem measurable_pathCost : Measurable (fun q : Config × SIPath => (walkCost q.1 q.2.walk : ℝ)) :=
  measurable_from_prod_countable_left (fun p => (Shape.measurable_walkCost p.walk).coe_nnreal_real)

def crossingSavingEvent {V : Type*} (ρ : Config × V → SIPath) (bHi : ℝ≥0)
    (E : Finset Edge) (gap : ℝ) : Set (SIInput V E) :=
  {z | (walkCost (siLowered bHi E z) (ρ z.1).walk : ℝ) ≤ (walkCost z.1.1 (ρ z.1).walk : ℝ)-gap}

theorem measurableSet_crossingSavingEvent {V : Type*} [MeasurableSpace V]
    {ρ : Config × V → SIPath} (hρ : Measurable ρ) (bHi : ℝ≥0) (E : Finset Edge) (gap : ℝ) :
    MeasurableSet (crossingSavingEvent ρ bHi E gap) :=
  measurableSet_le (measurable_pathCost.comp ((SI.measurable_lowered bHi E).prodMk (hρ.comp measurable_fst)))
    ((measurable_pathCost.comp (measurable_fst.fst.prodMk (hρ.comp measurable_fst))).sub_const gap)

theorem routeExcess_of_saved_competitor (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω ω' : Config) (p q : SIPath) (hends : p.start = q.start ∧ p.finish = q.finish)
    {saving : ℝ} (hp : 0 ≤ walkDefect B ω p.walk) (hq : 0 ≤ walkDefect B ω q.walk)
    (hsmall : walkDefect B ω p.walk + walkDefect B ω q.walk ≤ saving)
    (hsave : (walkCost ω' p.walk : ℝ) ≤ (walkCost ω p.walk : ℝ)-2*saving)
    (hunchanged : walkCost ω' q.walk = walkCost ω q.walk) : saving ≤ routeExcess ω' q := by
  rcases p with ⟨x, y, p⟩
  rcases q with ⟨x', y', q⟩
  change x=x' ∧ y=y' at hends
  obtain ⟨rfl, rfl⟩ := hends
  have hh := passageTime_gap_of_saved_competitor B ω ω' p q hp hq hsmall hsave hunchanged
  change saving ≤ (walkCost ω' q : ℝ) - (passageTime ω' x y : ℝ)
  linarith only [hh]

end AhlbergHoffman.Strict.Roads
