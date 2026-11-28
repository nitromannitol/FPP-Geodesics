/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.TubePrimitives

/-! # Canonical comparison records fit in the fixed primitive window

The inclusions hold at each
deterministic wall phase, before any tracking event or sample is selected.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def wallPhaseOrigin (I : Run P p S) (w : WorldKey) (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  Gauges.nominalOrigin I (Gauges.wallCopy I w j)+
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (Gauges.wallCopy I w j))) b

theorem inputWorld_wall (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Gauges.inputWorld I w (Gauges.wallCopy I w j) = w := by
  unfold Gauges.inputWorld
  have hw : (Gauges.wallCopy I w j).1.1 = w := rfl
  rw [hw]
  split_ifs <;> rfl

theorem roadAtPhase_wall_eq (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    let w := Gauges.worldKey kind o 0
    Gauges.roadAtPhase I w (Gauges.wallCopy I w j) b =
      World.road (inputRoad I (Gauges.transverse o)) (Gauges.retained I w) w
        (Gauges.seedCopy I (Gauges.wallCopy I w j) (wallPhaseOrigin I w j b)) (wallPhaseOrigin I w j b) := by
  intro w
  unfold Gauges.roadAtPhase
  rw [inputWorld_wall]
  fin_cases o <;> rfl

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
