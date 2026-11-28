/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Calibration.Defect
public import AhlbergHoffman.Strict.Roads.SavingCost
import AhlbergHoffman.Infra.RayGlue

/-! # Comparing two old physical routes with common endpoints

The saved old route is used only
as a competitor in the changed weights. No calibration of the output law is
assumed or inferred.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

def walkDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (ω : Config)
    {u v : ℤ × ℤ} (path : grid.Walk u v) : ℝ :=
  (walkCost ω path : ℝ) - (B ω 0 v - B ω 0 u)

theorem abs_walkCost_sub_le_defects (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) {u v : ℤ × ℤ} (p q : grid.Walk u v)
    (hp : 0 ≤ walkDefect B ω p) (hq : 0 ≤ walkDefect B ω q) :
    |(walkCost ω p : ℝ) - (walkCost ω q : ℝ)| ≤ walkDefect B ω p + walkDefect B ω q := by
  have he : (walkCost ω p : ℝ) - (walkCost ω q : ℝ) = walkDefect B ω p - walkDefect B ω q := by
    unfold walkDefect
    ring
  rw [he]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hq])

theorem excess_le_walkDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v)
    (hdom : B ω 0 v - B ω 0 u ≤ (passageTime ω u v : ℝ)) :
    (walkCost ω path : ℝ) - (passageTime ω u v : ℝ) ≤ walkDefect B ω path :=
  sub_le_sub le_rfl hdom

theorem passageTime_gap_of_saved_competitor (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω ω' : Config) {u v : ℤ × ℤ} (p q : grid.Walk u v) {saving : ℝ}
    (hp : 0 ≤ walkDefect B ω p) (hq : 0 ≤ walkDefect B ω q)
    (hsmall : walkDefect B ω p + walkDefect B ω q ≤ saving)
    (hsave : (walkCost ω' p : ℝ) ≤ (walkCost ω p : ℝ) - 2 * saving)
    (hunchanged : walkCost ω' q = walkCost ω q) :
    (passageTime ω' u v : ℝ) ≤ (walkCost ω' q : ℝ) - saving := by
  have hd := (le_abs_self _).trans (abs_walkCost_sub_le_defects B ω p q hp hq)
  have hpass : (passageTime ω' u v : ℝ) ≤ (walkCost ω' p : ℝ) := by
    exact_mod_cast Shape.passageTime_le_walkCost ω' p
  rw [hunchanged]
  linarith only [hd, hsmall, hsave, hpass]

end AhlbergHoffman.Strict.Roads
