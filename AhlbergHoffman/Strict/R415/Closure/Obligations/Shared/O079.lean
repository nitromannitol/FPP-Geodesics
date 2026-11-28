/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedConstruction
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalizedTransfer

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `h6_transfer_localized`. Transfer `H6` a.s. from the FULLY localized record. `ae_local_eq`
identifies localX and phasedX simultaneously at all slots; transfer primary
estimates, `PrimaryBounds`, flag probabilities and `ReplacementEstimates` through
that equality. The reduction of `H6` to the replacement inputs is used on
`localizedConstruction` only, where the charge identity is exact, never directly on
`fieldsAt`. -/
theorem h6_transfer_localized
    (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
    (hside : ∀ I : Run P p (sourceSchedule hPF hp hMoment hμ t), Improvement.Side I)
    (hloc : H6 (F := F) (localizedConstruction hPF hp hMoment hμ t)) :
    H6 (F := F) (construction hPF hp hMoment hμ t) := by
  intro I
  exact Proofs.PilotGeometry.h6_body_of_X_ae (fieldsAt hPF hp hMoment hμ I)
    (Improvement.localX hPF hp hMoment hμ I)
    (Proofs.PilotGeometry.ae_localX_eq hPF hp hMoment hμ I (hside I)) (hloc I)

end AhlbergHoffman.Strict.R415.Closure
