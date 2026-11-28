/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The fully localized record for the foreign-input H6 producer; only X is
changed from fieldsAt, and the resulting Z uses localX. Its charge is the exact
localCharge recipe. -/
def localizedFieldsAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Fields I :=
  { fieldsAt hPF hp hMoment hμ I with X := Improvement.localX hPF hp hMoment hμ I }

/-- The construction to which Output.h6_of_foreign applies with an exact
charge identity. -/
def localizedConstruction (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants) :
    Construction P p μ :=
  ⟨sourceSchedule hPF hp hMoment hμ t, localizedFieldsAt hPF hp hMoment hμ⟩

end AhlbergHoffman.Strict.R415.Closure
