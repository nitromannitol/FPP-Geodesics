/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TranslatedRule
public import AhlbergHoffman.Strict.Roads.WindowPeriodBound
public import AhlbergHoffman.Strict.Roads.PeriodStationarity

/-! # Calibration defects of translated physical side records

Covariance transfers the original
calibration increments together with the weights. No calibration for a
changed environment is introduced.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem windowWalk_defect_translate {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (ha : ∀ x y z, B ω x z = B ω x y + B ω y z)
    (hc : ∀ z x y, B (Shape.shift z ω) x y = B ω (x+z) (y+z))
    (R : ParametrizedWalk) (z : ℤ × ℤ) (a b : ℝ) :
    walkDefect B ω (windowWalk (translateRoad R z) a b) =
      walkDefect B (Shape.shift z ω) (windowWalk R a b) := by
  unfold windowWalk
  rw [occurrenceWalk_defect, occurrenceWalk_defect]
  have hv (j : ℤ) : (translateRoad R z).1.1 (j+0) = R.1.1 j + z := by
    simp only [translateRoad, add_zero]
  have hh := intervalDefect_reindex ha hc 0 z hv
    (show (⌊a⌋ : ℝ) ≤ ((⌊a⌋ + (⌈b⌉-⌊a⌋).toNat : ℤ) : ℝ) by
      exact_mod_cast (show ⌊a⌋ ≤ ⌊a⌋ + (⌈b⌉-⌊a⌋).toNat by omega))
  simpa only [Int.cast_zero, add_zero] using hh

theorem recordWalk_defect_translate {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (ha : ∀ x y z, B ω x z = B ω x y + B ω y z)
    (hc : ∀ z x y, B (Shape.shift z ω) x y = B ω (x+z) (y+z))
    (R : ParametrizedWalk) (z : ℤ × ℤ) (a b : ℝ) :
    walkDefect B ω (recordWalk (translateRoad R z) a b).walk =
      walkDefect B (Shape.shift z ω) (recordWalk R a b).walk := by
  change walkDefect B ω (windowWalk (translateRoad R z)
    (cutParameter (translateRoad R z) a) (lastParameter (translateRoad R z) b)) = _
  rw [R415.P1.cutParameter_translate,
    show lastParameter (translateRoad R z) b = lastParameter R b from rfl]
  exact windowWalk_defect_translate ha hc R z _ _

end AhlbergHoffman.Strict.Roads
