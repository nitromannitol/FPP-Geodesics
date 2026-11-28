/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MeanParameters

/-! # Ordered schedules satisfying the negative-mean numerical conditions

Fix H before
the request. Set that radius in each plan, and strengthen its progression
and lower threshold before n or either input rule is supplied.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

def meanSchedule {μ : PlaneNorm} (S : Schedule μ) (H : ℕ) : Schedule μ where
  constants := S.constants
  plan f r := { S.plan f r with H := H }
  threshold f r C c₀ hC hc₀ :=
    let t := meanThreshold ({ S.plan f r with H := H } : Plan f)
    ((S.threshold f r C c₀ hC hc₀).1*t.1,
      max (S.threshold f r C c₀ hC hc₀).2 t.2)

theorem meanSchedule_side {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : PlaneNorm} (S : Schedule μ) (H : ℕ) (hH : 66 ≤ H) (I : Run P p (meanSchedule S H)) :
    MeanSide I H := by
  have hd : ((meanThreshold I.plan).1 : ℕ) ∣ (I.n : ℕ) := by
    apply dvd_trans _ I.divisible
    change ((meanThreshold I.plan).1 : ℕ) ∣
      ((S.threshold I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ)*((meanThreshold I.plan).1 : ℕ)
    exact dvd_mul_left _ _
  have hn : (meanThreshold I.plan).2 ≤ I.n := (le_max_right _ _).trans I.large
  have ht := meanThreshold_spec I.plan I.n hd hn
  exact ⟨hH,rfl,ht.1,ht.2⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
