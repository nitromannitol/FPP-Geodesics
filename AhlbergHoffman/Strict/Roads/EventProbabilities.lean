/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Product-fibre and union bounds for the saving event

These textbook probability facts
retain the complete original and auxiliary factors explicitly.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

theorem measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    [IsFiniteMeasure M] {S T : Set Ω} (h : S ≤ᵐ[M] T) : M.real S ≤ M.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem measureReal_sub_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    [IsFiniteMeasure M] (S B E : Set Ω)
    (h : ∀ᵐ o ∂M, o ∈ S → o ∉ B → o ∈ E) : M.real S - M.real B ≤ M.real E := by
  have hm : M.real S ≤ M.real E + M.real B := by
    apply (measureReal_mono_ae M ?_).trans (measureReal_union_le E B)
    filter_upwards [h] with o ho hs
    by_cases hb : o ∈ B
    · exact Or.inr hb
    · exact Or.inl (ho hs hb)
  linarith only [hm]

theorem measureReal_prod_ge_of_fibres {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (M : Measure Ω) [IsProbabilityMeasure M] (ν : Measure A) [IsProbabilityMeasure ν]
    {S : Set (Ω × A)} (hS : MeasurableSet S) {F : Set Ω} (hF : MeasurableSet F)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcond : ∀ o ∉ F, ENNReal.ofReal (1-δ) ≤ ν (Prod.mk o ⁻¹' S)) :
    1-M.real F-δ ≤ (M.prod ν).real S := by
  classical
  have hlin : ENNReal.ofReal (1-δ) * M Fᶜ ≤ (M.prod ν) S := by
    rw [← lintegral_indicator_const hF.compl, Measure.prod_apply hS]
    apply lintegral_mono
    intro o
    by_cases ho : o ∈ Fᶜ
    · rw [Set.indicator_of_mem ho]
      exact hcond o ho
    · rw [Set.indicator_of_notMem ho]
      exact bot_le
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hδ1])] at hh
  change (1-δ)*M.real Fᶜ ≤ (M.prod ν).real S at hh
  rw [measureReal_compl hF, probReal_univ] at hh
  have hnonneg := measureReal_nonneg (μ := M) (s := F)
  have hp := mul_nonneg hδ0 hnonneg
  nlinarith only [hh, hp]

end AhlbergHoffman.Strict.Roads
