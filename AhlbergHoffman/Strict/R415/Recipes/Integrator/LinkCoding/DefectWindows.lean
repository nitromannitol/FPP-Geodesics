/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.PeriodDefects

/-! # Bounded signed intervals on completed-world copies of the input rules

The period envelope is
chosen before the two occurrence parameters. Thus these estimates also
apply to parameters selected using other roads and the whole world.
No independence of a selected interval and its defect envelope is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def direction (I : Run P p S) : Fin 2 → Plane :=
  Fin.cases (directionA I.plan.g) (fun _ => directionB I.plan.g)

/-- Both original rules, with their actual common private field. -/
def inputRoad (I : Run P p S) (o : Fin 2) :
    AdmissibleRoad P I.n I.plan.g.frame (direction I o) ((I.plan.g.s : ℝ) / 1000) I.U :=
  Fin.cases I.roads.2.1 (fun _ => I.roads.2.2) o

theorem integral_inputRoad_signedPeriod_le (I : Run P p S) (o : Fin 2) :
    letI := I.U.sampleMeasurable
    (∫ q, signedPeriod I.f.h (inputRoad I o) q 0
      ∂P.prod (Measure.infinitePi I.U.law)) ≤ I.β := by
  let := I.U.sampleMeasurable
  simp only [signedPeriod, roadCut, Int.cast_zero, zero_add, Run.β, P10.pairMean]
  fin_cases o
  · exact le_max_left _ _
  · exact le_max_right _ _

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
