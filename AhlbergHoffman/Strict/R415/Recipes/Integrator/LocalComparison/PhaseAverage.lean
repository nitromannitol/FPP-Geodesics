/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Spatial

/-! # Averaging over the actual, possibly correlated label phases

The finite choice is measurable in the full
phase sigma-algebra. Independence is used only between spatial inputs
and that sigma-algebra, never between two labels' phase values.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem phaseMeasurable_phase (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable[Fields.phaseSigma (I := I)] (Gauges.phase I r) := by
  unfold Gauges.phase
  split
  · exact World.measurable_coordinate ⟨r.1.1, Gauges.copyOrigin I r, rfl⟩
  · exact measurable_const

omit [IsProbabilityMeasure F] in
theorem integrable_phase_choice (I : Run P p S) {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : I.Ω → α) (hq : Measurable[Fields.phaseSigma (I := I)] q)
    (f : α → I.Ω → ℝ) (hfi : ∀ a, Integrable (f a) (I.Q F)) :
    Integrable (fun ω => f (q ω) ω) (I.Q F) := by
  have hA (a : α) : MeasurableSet (q ⁻¹' {a}) :=
    (Recipes.Integrator.observation_le I _) _ (hq (measurableSet_singleton a))
  have heq : (fun ω => f (q ω) ω) =
      (fun ω => ∑ a : α, (q ⁻¹' {a}).indicator (f a) ω) := by
    funext ω
    simp [Set.indicator, eq_comm]
  rw [heq]
  exact integrable_finsetSum _ (fun a _ => (hfi a).indicator (hA a))

theorem integral_phase_choice (I : Run P p S) {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : I.Ω → α) (hq : Measurable[Fields.phaseSigma (I := I)] q)
    (f : α → I.Ω → ℝ) (hfm : ∀ a, Measurable[spatialSigma I] (f a))
    (hfi : ∀ a, Integrable (f a) (I.Q F)) :
    (∫ ω, f (q ω) ω ∂I.Q F) =
      ∑ a : α, (I.Q F (q ⁻¹' {a})).toReal * ∫ ω, f a ω ∂I.Q F := by
  have hA (a : α) : MeasurableSet[Fields.phaseSigma (I := I)] (q ⁻¹' {a}) :=
    hq (measurableSet_singleton a)
  have hAg (a : α) : MeasurableSet (q ⁻¹' {a}) :=
    (Recipes.Integrator.observation_le I _) _ (hA a)
  have heq : (fun ω => f (q ω) ω) =
      (fun ω => ∑ a : α, (q ⁻¹' {a}).indicator (f a) ω) := by
    funext ω
    simp [Set.indicator, eq_comm]
  rw [heq, integral_finsetSum _ (fun a _ => (hfi a).indicator (hAg a))]
  exact Finset.sum_congr rfl (fun a _ => integral_phaseIndicator_mul I (hA a) (hfm a))

theorem integral_phase_choice_le (I : Run P p S) {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : I.Ω → α) (hq : Measurable[Fields.phaseSigma (I := I)] q)
    (f : α → I.Ω → ℝ) (hfm : ∀ a, Measurable[spatialSigma I] (f a))
    (hfi : ∀ a, Integrable (f a) (I.Q F)) {K : ℝ}
    (hK : ∀ a, (∫ ω, f a ω ∂I.Q F) ≤ K) :
    (∫ ω, f (q ω) ω ∂I.Q F) ≤ K := by
  rw [integral_phase_choice I q hq f hfm hfi]
  have hAg (a : α) : MeasurableSet (q ⁻¹' {a}) :=
    (Recipes.Integrator.observation_le I _) _ (hq (measurableSet_singleton a))
  have hw : ∑ a : α, (I.Q F (q ⁻¹' {a})).toReal = 1 := by
    simpa only [Finset.mem_univ, Finset.coe_univ, Set.preimage_univ, measure_univ,
      ENNReal.toReal_one, Measure.real] using
      (sum_measureReal_preimage_singleton (μ := I.Q F) Finset.univ (fun a _ => hAg a))
  calc
    _ ≤ ∑ a : α, (I.Q F (q ⁻¹' {a})).toReal * K :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hK a) ENNReal.toReal_nonneg)
    _ = K := by rw [← Finset.sum_mul, hw, one_mul]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
