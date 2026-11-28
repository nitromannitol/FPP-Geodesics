/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Averages
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Applying the probability averaging implication to a finite Palm measure -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

universe u

namespace AhlbergHoffman.A2.PartC.RowCalibration

/-- Normalization and a measurable universe lift allow the supplied probability implication
to be used on a finite measure on a countably coded state space. -/
theorem ae_zero_of_finite_average
    (hzero : ∀ {α : Type u} [MeasurableSpace α] (Q' : Measure α) [IsProbabilityMeasure Q']
      (S : α → α), MeasurePreserving S Q' Q' →
      ∀ d : α → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
        (∀ᵐ a ∂Q', Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] a)) atTop
          (𝓝 0)) → ∀ᵐ a ∂Q', d a = 0)
    {X : Type} [MeasurableSpace X] (Q : Measure X) [IsFiniteMeasure Q]
    (S : X → X) (hS : MeasurePreserving S Q Q)
    (d : X → ℝ) (hd : Measurable d) (hd0 : ∀ a, 0 ≤ d a)
    (havg : ∀ᵐ a ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, d (S^[j] a)) atTop (𝓝 0)) :
    ∀ᵐ a ∂Q, d a = 0 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  have : NeZero Q := ⟨hQ⟩
  let Qn : Measure X := (Q univ)⁻¹ • Q
  have : IsProbabilityMeasure Qn := inferInstance
  have heq : ae Qn = ae Q := by
    ext p
    exact Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top Q univ))
  let e : X ≃ᵐ ULift.{u} X := MeasurableEquiv.ulift.symm
  let T : ULift.{u} X → ULift.{u} X := fun x => e (S (e.symm x))
  have hTm : Measurable T := e.measurable.comp (hS.measurable.comp e.symm.measurable)
  have hT : MeasurePreserving T (Qn.map e) (Qn.map e) := by
    refine ⟨hTm, ?_⟩
    rw [Measure.map_map hTm e.measurable]
    have hc : T ∘ e = e ∘ S := by funext x; simp only [T, Function.comp_apply, e.symm_apply_apply]
    rw [hc, ← Measure.map_map e.measurable hS.measurable, (hS.smul_measure (Q univ)⁻¹).map_eq]
  have hiter (n : ℕ) (x : X) : T^[n] (e x) = e (S^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact congrArg e (congrArg S (e.symm_apply_apply _))
  have hlim : ∀ᵐ x ∂Qn.map e, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, (d ∘ e.symm) (T^[j] x)) atTop (𝓝 0) := by
    rw [← e.map_ae]
    change ∀ᵐ x ∂Qn, _
    rw [heq]
    filter_upwards [havg] with x hx
    simpa only [hiter, Function.comp_apply, e.symm_apply_apply] using hx
  have hz := hzero (Qn.map e) T hT (d ∘ e.symm) (hd.comp e.symm.measurable)
    (fun x => hd0 _) hlim
  rw [← e.map_ae] at hz
  change ∀ᵐ x ∂Qn, d (e.symm (e x)) = 0 at hz
  simpa only [heq, e.symm_apply_apply] using hz

end AhlbergHoffman.A2.PartC.RowCalibration
