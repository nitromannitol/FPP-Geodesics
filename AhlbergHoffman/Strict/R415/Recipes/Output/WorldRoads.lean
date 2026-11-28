/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Realization
public import AhlbergHoffman.Strict.R415.Integrator.HLocal

/-! # H7 from world-level road properties of the output

These concern tracking, actual cuts and input locality of the improved road.

`h7_of_worldRoads` reduces H7 to the world-level road properties (`IsWorldRoad`) of the
two output fields on the common world, for ONE private field `outputField` shared by
both directions and the measure-preserving `realize`. Nothing is assumed about the
realization: it is constructed in `Realization.lean`. The remaining hypotheses are the
road fields of the world output itself, with the structural radius `ROut` and tracking
`CTr * s` of the schedule.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

/-- The nominal direction of output `o`: `A` for `0`, `B` for `1`. -/
def outputDirection {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) : Plane :=
  Fin.cases (Roads.directionA g) (fun _ => Roads.directionB g) o

/-- The world-level S2 property of output `o` of a run, at the schedule's structural
tracking constant and output radius. -/
def OutputIsWorldRoad {S : Schedule μ} (I : Run P p S) (κ : KeyShift)
    (R : I.Ω → ParametrizedWalk) (o : Fin 2) : Prop :=
  IsWorldRoad I.U I.periods I.plan.phaseSize F κ I.n I.plan.g.frame (outputDirection I.plan.g o)
    (I.constants.CTr * (I.plan.g.s : ℝ)) I.constants.ROut R

/-- H7 from the world-level S2 properties of the two outputs. The private field and its
measure-preserving realization with the original-weight identity are constructed. -/
theorem h7_of_worldRoads (S : Construction P p μ) (hPF : IsIIDWeights P F)
    (κ : Run P p S.schedule → KeyShift)
    (hroad : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o : Fin 2,
      OutputIsWorldRoad (F := F) I (κ I) ((S.fields I).output M o) o) :
    H7 (F := F) S := by
  intro I M hM
  let U := outputField I.U I.periods I.plan.phaseSize F (κ I)
  let := U.sampleMeasurable
  refine ⟨U, realize I.U I.periods I.plan.phaseSize, ?_, ?_, ?_⟩
  · exact measurePreserving_realize I.U I.periods I.plan.phaseSize F hPF (κ I)
  · exact Filter.Eventually.of_forall fun q => weights_realize I.U I.periods I.plan.phaseSize q
  · exact ⟨(hroad I M hM 0).toRoad I.U I.periods I.plan.phaseSize F hPF,
      (hroad I M hM 1).toRoad I.U I.periods I.plan.phaseSize F hPF, rfl, rfl⟩

end AhlbergHoffman.Strict.R415.Recipes.Output
