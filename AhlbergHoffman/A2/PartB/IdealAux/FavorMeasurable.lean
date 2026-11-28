/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events

/-!
# Measurability of the favorable relation

The favorable relation is built from coalescence and the end order of measurable path
families, so each slice is a Borel set.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Every slice of the favorable relation of measurable families is measurable. -/
theorem measurableSet_favorableRel (β : Bool) {FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hFE : Measurable FE) (hG : Measurable G) (x y : ℤ × ℤ) :
    MeasurableSet {ω | FavorableRel β FE G ω x y} := by
  have hFE0 : Measurable fun ω => FE ω 0 := (measurable_pi_apply (0 : ℤ × ℤ)).comp hFE
  have hGx : Measurable fun ω => G ω x := (measurable_pi_apply x).comp hG
  have hGy : Measurable fun ω => G ω y := (measurable_pi_apply y).comp hG
  cases β
  · simp only [FavorableRel, Bool.false_eq_true, ite_false, ofPred_or]
    exact (Transfer.measurableSet_coalesce hGy hGx).union
      (Transfer.measurableSet_endsCCW hFE0 hGx hGy)
  · simp only [FavorableRel, ite_true, ofPred_or]
    exact (Transfer.measurableSet_coalesce hGy hGx).union
      (Transfer.measurableSet_endsCCW hFE0 hGy hGx)

end AhlbergHoffman.A2.PartB.Ideal
