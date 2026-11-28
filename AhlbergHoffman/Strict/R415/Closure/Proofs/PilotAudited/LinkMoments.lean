/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Producer
import Mathlib.Tactic

/-! # Label comparisons and link moments for the actual record

* **Label comparisons.** The record's potential, registrations and cells are the recipe's, so the
  proved `integrable_potential` and the local comparison estimate (given the local side
  conditions) give `LabelComparisons`.
* **Link moments.** The ordered baseline budget is the chosen witness of the aligned
  theorem `linkMoments_aligned`. It applies to the record with the localized link field
  `localX`. Almost surely `localX = phasedX`, so the moments of the record with the phased
  link field are the same, link by link and for the two positive primary parts. The negative link
  means are bounded by the negative link constant.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Label comparisons of the actual record**, from the local side conditions. -/
theorem labelComparisons_fieldsAt {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (hside : Closure.Improvement.Side I) :
    LabelComparisons (F := F) (fieldsAt hPF hp hMoment hμ I) :=
  ⟨fun l => Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l,
    Recipes.Integrator.LocalComparison.localComparisonInputs hPF hp hMoment hμ I hside.local_side⟩

/-- **Link moments of the actual record**, from the aligned wiring theorem at the ordered baseline
budget, the a.s. agreement of the localized and phased link fields, and the negative link means. -/
theorem linkMoments_fieldsAt {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (hside : Closure.Improvement.Side I)
    (hloc : ∀ᵐ ω ∂I.Q F, ∀ a, Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω =
      Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω)
    (hXm : ∀ a, Measurable (Closure.Improvement.phasedX hPF hp hMoment hμ I a 0))
    (hbm : ∀ o, Measurable (Closure.Improvement.localBaseline hPF hp hMoment hμ I o 0))
    (hem : ∀ o, Measurable (Closure.Improvement.localError hPF hp hMoment hμ I o 0))
    (hneg : ∀ a, Integrable (fun ω =>
      max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F))
    {CN : ℝ} (hmean : ∀ a, (∫ ω, max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω /
      I.β)) 0 ∂I.Q F) ≤ CN)
    (hH : I.plan.H = 66) (hC : I.plan.Cnet = 100)
    (hCB : baselineBudget hPF hp hMoment hμ (F := F) I.f 66 100 ≤ I.constants.C₀)
    (hA : (I.plan.links : ℝ) * CN + 2 * I.constants.C₀ ≤ I.plan.A) :
    LinkMoments (F := F) (fieldsAt hPF hp hMoment hμ I) := by
  have spec := Classical.choose_spec (Closure.Improvement.linkMoments_aligned hPF hp hMoment hμ
    (F := F))
  let v' : Fields I :=
    { fieldsAt hPF hp hMoment hμ I with X := Closure.Improvement.localX hPF hp hMoment hμ I }
  have hneg' : ∀ a, Integrable (fun ω =>
      max (-(Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F) :=
    fun a => (hneg a).congr (hloc.mono fun ω h => by simp only [h a])
  have heq : ∀ a, (∫ ω, max (-(Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω / I.β)) 0
      ∂I.Q F) = ∫ ω, max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0
      ∂I.Q F :=
    fun a => integral_congr_ae (hloc.mono fun ω h => by simp only [h a])
  have hmean' : ∀ a, (∫ ω, max (-(Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω / I.β)) 0
      ∂I.Q F) ≤ CN := fun a => (heq a).le.trans (hmean a)
  have hCB' : (baselineBudget hPF hp hMoment hμ (F := F)).at I ≤ I.constants.C₀ := by
    unfold Closure.Improvement.StructuralConstant.at
    rw [hH, hC]
    exact hCB
  have hLM : LinkMoments (F := F) v' := spec _ I hside v' rfl rfl rfl hCB' hneg' hmean' hA
  have hZ : ∀ o, (fun ω => v'.positivePrimary o ω) =ᵐ[I.Q F]
      fun ω => (fieldsAt hPF hp hMoment hμ I).positivePrimary o ω := by
    intro o
    filter_upwards [hloc] with ω h
    simp only [Fields.positivePrimary, Fields.Z, v', h]
    rfl
  refine ⟨hXm, hneg, fun o => ?_, fun o => (hLM.integrable_primary o).congr (hZ o), ?_⟩
  · exact ((hbm o).min (((hXm _).div_const _).add (hem o))).max measurable_const
  · have h1 : ∀ a, (∫ ω, max (-((fieldsAt hPF hp hMoment hμ I).X a 0 ω / I.β)) 0 ∂I.Q F) =
        ∫ ω, max (-(v'.X a 0 ω / I.β)) 0 ∂I.Q F := fun a => (heq a).symm
    have h2 : ∀ o, (∫ ω, (fieldsAt hPF hp hMoment hμ I).positivePrimary o ω ∂I.Q F) =
        ∫ ω, v'.positivePrimary o ω ∂I.Q F := fun o => (integral_congr_ae (hZ o)).symm
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun o _ => h2 o]
    exact hLM.total_mean

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
