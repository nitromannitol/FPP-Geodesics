/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.TailMaximum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Tonelli assembly for the integrated selected-tail estimate

The level-count input is a hypothesis here; the sparse estimate supplies it.
Stating it separately keeps the layer-cake argument reusable.
-/

public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem measurable_joint_admissibleLevel {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] (U : ι → Ω → ℝ≥0) (hU : ∀ z, Measurable (U z))
    (P : List ι → Prop) :
    Measurable (fun p : ℝ × Ω => admissibleMarkedMaximum (thresholdField U p.1) P p.2) := by
  let I (z : ι) (p : ℝ × Ω) := decide (p.1 < (U z p.2 : ℝ))
  have hI z : Measurable (I z) := by
    apply measurable_to_bool
    have hUz : Measurable (fun p : ℝ × Ω => (U z p.2 : ℝ)) := by
      simpa only [Function.comp_def] using (measurable_coe_nnreal_real.comp (hU z)).comp measurable_snd
    simpa only [I, Set.preimage, mem_singleton_iff, decide_eq_true_eq] using
      measurableSet_lt measurable_fst hUz
  exact measurable_admissibleMarkedMaximum I hI P

theorem measurable_admissibleTailMaximum {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] (U : ι → Ω → ℝ≥0) (hU : ∀ z, Measurable (U z))
    (P : List ι → Prop) (T : ℝ) : Measurable (admissibleTailMaximum U P T) := by
  classical
  have hterm z : Measurable (fun ω => if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) := by
    have hR : Measurable (fun ω => (U z ω : ℝ)) := by
      simpa only [Function.comp_def] using measurable_coe_nnreal_real.comp (hU z)
    have hE : MeasurableSet {ω | T < (U z ω : ℝ)} := measurableSet_lt measurable_const hR
    have hV : Measurable (fun ω => (U z ω : ℝ≥0∞)) := by
      simpa only [Function.comp_def] using measurable_coe_nnreal_ennreal.comp (hU z)
    exact hV.piecewise hE measurable_const
  have hsum (l : List ι) : Measurable
      (fun ω => (l.map (fun z => if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0)).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons z l ih =>
      simpa only [List.map_cons, List.sum_cons, Pi.add_def] using (hterm z).add ih
  apply Measurable.iSup
  intro l
  by_cases hl : P l
  · simpa only [ite_eq_left hl] using hsum l.dedup
  · simp only [ite_eq_right hl]
    exact measurable_const

theorem integrated_tail_of_level_bound_on_Ici {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (U : ι → Ω → ℝ≥0) (hU : ∀ z, Measurable (U z)) (P : List ι → Prop)
    (p : ℝ → ℝ≥0) {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hlevel : ∀ t : ℝ, T ≤ t →
      (∫⁻ ω, admissibleMarkedMaximum (thresholdField U t) P ω ∂Q) ≤
        ENNReal.ofReal (C * Real.sqrt (p t))) :
    (∫⁻ ω, admissibleTailMaximum U P T ω ∂Q) ≤
      ENNReal.ofReal C * (ENNReal.ofReal T * ENNReal.ofReal (Real.sqrt (p T)) +
        ∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt (p t))) := by
  have hhead : Measurable (admissibleMarkedMaximum (thresholdField U T) P) :=
    measurable_admissibleMarkedMaximum _ (measurable_thresholdField U hU T) P
  have hthead : Measurable (fun ω => ENNReal.ofReal T *
      admissibleMarkedMaximum (thresholdField U T) P ω) := by
    simpa only [Pi.mul_def] using (measurable_const.mul hhead :
      Measurable ((fun _ : Ω => ENNReal.ofReal T) * admissibleMarkedMaximum (thresholdField U T) P))
  have hF := measurable_joint_admissibleLevel U hU P
  have hF' : AEMeasurable
      (Function.uncurry (fun t ω => admissibleMarkedMaximum (thresholdField U t) P ω))
      ((volume.restrict (Ioi T)).prod Q) := by
    simpa only [Function.uncurry_def] using hF.aemeasurable
  have hswap := lintegral_lintegral_swap hF'
  have hbound : (∫⁻ t in Ioi T, ∫⁻ ω, admissibleMarkedMaximum (thresholdField U t) P ω ∂Q) ≤
      ∫⁻ t in Ioi T, ENNReal.ofReal (C * Real.sqrt (p t)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hlevel t ht.le
  have hconst : (∫⁻ t in Ioi T, ENNReal.ofReal (C * Real.sqrt (p t))) =
      ENNReal.ofReal C * ∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt (p t)) := by
    simp_rw [ENNReal.ofReal_mul hC]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc (∫⁻ ω, admissibleTailMaximum U P T ω ∂Q)
      ≤ ∫⁻ ω, ENNReal.ofReal T * admissibleMarkedMaximum (thresholdField U T) P ω +
          (∫⁻ t in Ioi T, admissibleMarkedMaximum (thresholdField U t) P ω) ∂Q :=
        lintegral_mono (admissibleTailMaximum_le_layercake U P hT)
    _ = ENNReal.ofReal T * (∫⁻ ω, admissibleMarkedMaximum (thresholdField U T) P ω ∂Q) +
        (∫⁻ t in Ioi T, ∫⁻ ω, admissibleMarkedMaximum (thresholdField U t) P ω ∂Q) := by
      rw [lintegral_add_left hthead, lintegral_const_mul _ hhead, ← hswap]
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal (C * Real.sqrt (p T)) +
        (∫⁻ t in Ioi T, ENNReal.ofReal (C * Real.sqrt (p t))) :=
      add_le_add (mul_le_mul' le_rfl (hlevel T le_rfl)) hbound
    _ = _ := by
      rw [hconst, ENNReal.ofReal_mul hC, mul_add]
      ac_rfl

end AhlbergHoffman.Strict.R415.P4
