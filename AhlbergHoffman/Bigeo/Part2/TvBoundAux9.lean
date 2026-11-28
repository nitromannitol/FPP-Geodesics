/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The total variation bound from a second moment
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_abs_sub_le {α : Type*} [MeasurableSpace α] (P ν : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hν : ν ≪ P) (M : ℝ)
    (hM : ∫⁻ ω, (ν.rnDeriv P ω) ^ 2 ∂P ≤ ENNReal.ofReal M) (A : Set α) (hA : MeasurableSet A) :
    |(ν A).toReal - (P A).toReal| ≤ Real.sqrt (M - 1) / 2 := by
  set L := ν.rnDeriv P with hL
  have hLm : Measurable L := Measure.measurable_rnDeriv _ _
  have hfin : ∀ᵐ ω ∂P, L ω < ∞ := Measure.rnDeriv_lt_top _ _
  set g : α → ℝ := fun ω => (L ω).toReal with hg
  have hgm : Measurable g := hLm.ennreal_toReal
  have h1 : ∫⁻ ω, L ω ∂P = 1 := by rw [Measure.lintegral_rnDeriv hν]; simp
  have hgi : Integrable g P :=
    integrable_toReal_of_lintegral_ne_top hLm.aemeasurable (by rw [h1]; simp)
  have hgint : ∫ ω, g ω ∂P = 1 := by
    rw [hg, integral_toReal hLm.aemeasurable hfin, h1]; simp
  have hset : ∫ ω in A, g ω ∂P = (ν A).toReal := by
    have := Measure.setIntegral_toReal_rnDeriv hν A
    simpa [measureReal_def] using this
  have hsetc : ∫ ω in Aᶜ, g ω ∂P = (ν Aᶜ).toReal := by
    have := Measure.setIntegral_toReal_rnDeriv hν Aᶜ
    simpa [measureReal_def] using this
  have hg2 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P = ∫⁻ ω, L ω ^ 2 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hfin] with ω hω
    rw [hg]
    simp only
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
  have hfin2 : ∫⁻ ω, L ω ^ 2 ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hg2i : Integrable (fun ω => g ω ^ 2) P := by
    refine ⟨(hgm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), hg2]
    exact hfin2.lt_top
  have hg2val : ∫ ω, g ω ^ 2 ∂P ≤ max M 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hgm.pow_const 2).aestronglyMeasurable, hg2]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    rw [ENNReal.toReal_ofReal'] at this
    exact this
  -- u = g - 1
  have hu2 : ∫ ω, (g ω - 1) ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P - 1 := by
    have : ∀ ω, (g ω - 1) ^ 2 = g ω ^ 2 - 2 * g ω + 1 := fun ω => by ring
    simp_rw [this]
    have i1 : Integrable (fun ω => g ω ^ 2 - 2 * g ω) P := hg2i.sub (hgi.const_mul 2)
    have i2 : Integrable (fun ω => 2 * g ω) P := hgi.const_mul 2
    rw [integral_add i1 (integrable_const _), integral_sub hg2i i2, integral_const_mul, hgint]
    simp
    ring
  have hu2i : Integrable (fun ω => (g ω - 1) ^ 2) P := by
    have : ∀ ω, (g ω - 1) ^ 2 = g ω ^ 2 - 2 * g ω + 1 := fun ω => by ring
    simp_rw [this]
    have i1 : Integrable (fun ω => g ω ^ 2 - 2 * g ω) P := hg2i.sub (hgi.const_mul 2)
    exact i1.add (integrable_const _)
  have hnn : 0 ≤ ∫ ω, (g ω - 1) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  set s : ℝ := (ν A).toReal - (P A).toReal with hs
  have hPA : ∫ ω in A, (1 : ℝ) ∂P = (P A).toReal := by simp [measureReal_def]
  have hPAc : ∫ ω in Aᶜ, (1 : ℝ) ∂P = (P Aᶜ).toReal := by simp [measureReal_def]
  have hA1 : ∫ ω in A, (g ω - 1) ∂P = s := by
    rw [integral_sub hgi.integrableOn (integrable_const _).integrableOn, hset, hPA]
  have hA2 : ∫ ω in Aᶜ, (g ω - 1) ∂P = -s := by
    rw [integral_sub hgi.integrableOn (integrable_const _).integrableOn, hsetc, hPAc]
    have e1 : (ν Aᶜ).toReal = 1 - (ν A).toReal := by
      rw [prob_compl_eq_one_sub hA]
      rw [ENNReal.toReal_sub_of_le prob_le_one (by simp)]; simp
    have e2 : (P Aᶜ).toReal = 1 - (P A).toReal := by
      rw [prob_compl_eq_one_sub hA]
      rw [ENNReal.toReal_sub_of_le prob_le_one (by simp)]; simp
    rw [e1, e2, hs]; ring
  have iu : Integrable (fun ω => g ω - 1) P := hgi.sub (integrable_const _)
  have iu4 : Integrable (fun ω => 4 * s * (g ω - 1)) P := iu.const_mul _
  have iu4' : Integrable (fun ω => -4 * s * (g ω - 1)) P := iu.const_mul _
  have key : 4 * s ^ 2 ≤ ∫ ω, (g ω - 1) ^ 2 ∂P := by
    have hA3 : ∫ ω in A, (g ω - 1) ^ 2 ∂P ≥ ∫ ω in A, (4 * s * (g ω - 1) - 4 * s ^ 2) ∂P := by
      apply setIntegral_mono_on _ hu2i.integrableOn hA
      · intro ω _; nlinarith [sq_nonneg (g ω - 1 - 2 * s)]
      · exact (iu4.sub (integrable_const _)).integrableOn
    have hA4 : ∫ ω in Aᶜ, (g ω - 1) ^ 2 ∂P ≥ ∫ ω in Aᶜ, (-4 * s * (g ω - 1) - 4 * s ^ 2) ∂P := by
      apply setIntegral_mono_on _ hu2i.integrableOn hA.compl
      · intro ω _; nlinarith [sq_nonneg (g ω - 1 + 2 * s)]
      · exact (iu4'.sub (integrable_const _)).integrableOn
    have e3 : ∫ ω in A, (4 * s * (g ω - 1) - 4 * s ^ 2) ∂P = 4 * s * s - 4 * s ^ 2 * (P A).toReal := by
      rw [integral_sub iu4.integrableOn (integrable_const _).integrableOn, integral_const_mul, hA1]
      simp [measureReal_def]
      ring
    have e4 : ∫ ω in Aᶜ, (-4 * s * (g ω - 1) - 4 * s ^ 2) ∂P =
        -4 * s * (-s) - 4 * s ^ 2 * (P Aᶜ).toReal := by
      rw [integral_sub iu4'.integrableOn (integrable_const _).integrableOn, integral_const_mul, hA2]
      simp [measureReal_def]
      ring
    have e5 : (P A).toReal + (P Aᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hA]; simp
    have := integral_add_compl hA hu2i
    nlinarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∫ ω, g ω ^ 2 ∂P - 1 := hu2 ▸ hnn
    rcases le_total M 0 with h | h
    · rw [max_eq_right h] at hg2val; linarith
    · rw [max_eq_left h] at hg2val; linarith
  have hsq : s ^ 2 ≤ (Real.sqrt (M - 1) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    rw [max_eq_left (by linarith)] at hg2val
    linarith
  exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h => abs_le.2 h

end AhlbergHoffman.Bigeo.Part2
