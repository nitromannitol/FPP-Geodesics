/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Compatibility name for the explicit ordered witness. Its final frame
is chosen after e,T,εy; no epsilon over OrderedNumeric remains. -/
def orderedData : OrderedData μ := sourceOrderedData hPF hp hMoment hμ

/-- The final threshold is supplied after every uniform estimate;
constants, finite menus, both diagrams and geometry remain the one joint
choice. -/
def sourceSchedule (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants) :
    Schedule μ := withThreshold (orderedData hPF hp hMoment hμ).schedule.constants
      (orderedData hPF hp hMoment hμ).schedule.plan t

/-- The proposition expanded field by field. -/
def numericTarget : Prop :=
  OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ)

end AhlbergHoffman.Strict.R415.Closure
