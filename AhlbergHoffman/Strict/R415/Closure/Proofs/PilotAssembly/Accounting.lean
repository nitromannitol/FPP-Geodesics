/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Output.Accounting
import Mathlib.Tactic

/-! # The accounting inputs of the actual record

`Integrator.AccountingInputs` reads only the record's charge and output, which are the localized
charge and output at the ordered radius, as in `Output.localFields` for any recipe data;
`Output.accountingInputs_aligned` supplies it for the localized record and the
aligned cut gauges. The charges are integrable from the measurability of the localized fields, the
integrability of `Z` and that of the spare periods, which comes from the replacement inputs at the
ordered spare constant.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The actual record satisfies the accounting inputs** for the localized record at the ordered
radius and the aligned cut gauges. -/
theorem accountingInputs_fieldsAt
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
    (hside : ∀ I : Run P p (sourceSchedule hPF hp hMoment hμ t), Closure.Improvement.Side I)
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) :
    AccountingInputs (F := F) I (fieldsAt hPF hp hMoment hμ I) (radiusAt hPF hp hMoment hμ I.f)
      (le_max_left _ _)
      (Closure.Output.localCarrier hPF hp hMoment hμ (radiusAt hPF hp hMoment hμ I.f)
        (le_max_left _ _) I)
      (Closure.Improvement.cutGauge hPF hp hMoment hμ I) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -, -⟩ := hnumeric
  obtain ⟨κ, -⟩ := h13 I.f I.request 0
  let D : RecipeData I κ (radiusAt hPF hp hMoment hμ I.f) (le_max_left _ _) :=
    ⟨fun _ _ _ => 0, fun _ _ => 0, ⟨∅, ∅, fun _ => 0, 0, 0, 0, 0⟩⟩
  have h := Closure.Output.accountingInputs_aligned hPF hp hMoment hμ (F := F) _ I (hside I)
    (radiusAt hPF hp hMoment hμ I.f) (le_max_left _ _) D
  exact ⟨h.localCharge, h.remainder_measurable, h.gauge_integrable, h.displacement, h.covariance⟩

/-- **The actual record's charges are integrable.** -/
theorem integrable_charge_fieldsAt
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
    (hside : ∀ I : Run P p (sourceSchedule hPF hp hMoment hμ t), Closure.Improvement.Side I)
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (M : ℝ) (o : Fin 2) (i : ℤ) :
    Integrable ((fieldsAt hPF hp hMoment hμ I).charge M o i) (I.Q F) := by
  have hRI := replacementInputs_ordered hPF hp hMoment hμ hnumeric I (hside I)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15⟩ := hnumeric
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK⟩ := h15 I.f I.request
  obtain ⟨C₀, hC₀⟩ := Closure.Improvement.primaryMinimum_bound hPF hp hMoment hμ (F := F)
  have hm := Closure.Improvement.measurable_localFields hPF hp hMoment hμ (F := F) _ I o
  have hZ : ∀ j, Measurable (Closure.Output.localZ hPF hp hMoment hμ I o j) := fun j =>
    (hm j).1.min ((((hm j).2.2.2.2.2.2 (Links.primaryLink I o)).div_const I.β).add (hm j).2.1)
  exact Recipes.Output.integrable_slotCharge hZ (fun j => (hm j).2.2.2.2.1 0)
    (fun j => (hm j).2.2.2.2.1 1) (fun j => (hm j).2.2.2.1)
    (fun j => (hC₀ _ I (hside I) o j).1.congr
      (Closure.Improvement.ae_localPrimaryMinimum_eq hPF hp hMoment hμ _ I (hside I) o j).symm)
    (hRI.integrable_spare o) hK M (radiusAt hPF hp hMoment hμ I.f) i

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly
