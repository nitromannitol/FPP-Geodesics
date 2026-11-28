/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.Bounded
public import CurvatureVariance.Infra.FPP.ConcentrationRestricted

/-! # Concentration for a finite family of actual self-avoiding paths -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

theorem ae_minCost_le_of_bounded {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (CurvatureVariance.Config 1)} (hPF : CurvatureVariance.IsIIDWeights P F)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M)
    {𝓕 : Finset (Finset (CurvatureVariance.Edge 1))} {h𝓕 : 𝓕.Nonempty}
    {L : ℕ} (hL : ∀ S ∈ 𝓕, S.card ≤ L) :
    ∀ᵐ ω ∂P, minCost 𝓕 h𝓕 ω ≤ L * M := by
  have hall : ∀ᵐ ω ∂P, ∀ e : CurvatureVariance.Edge 1, (ω e : ℝ) ≤ M := by
    apply ae_all_iff.mpr
    intro e
    exact ((hPF.2 e).measurePreserving (measurable_pi_apply e)).quasiMeasurePreserving.ae hbound
  filter_upwards [hall] with ω hω
  obtain ⟨S, hS⟩ := h𝓕
  calc
    _ ≤ ∑ e ∈ S, (ω e : ℝ) := minCost_le hS
    _ ≤ ∑ _ ∈ S, M := Finset.sum_le_sum fun e _ => hω e
    _ = S.card * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hL S hS) hM

/-- The full bounded-weight statement, including zero length or zero clipping level. -/
theorem measure_abs_minCost_sub_gt_le_nonneg {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (CurvatureVariance.Config 1)} (hPF : CurvatureVariance.IsIIDWeights P F)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y : ℝ≥0 ∂F, (y : ℝ) ≤ M)
    (𝓕 : Finset (Finset (CurvatureVariance.Edge 1))) (h𝓕 : 𝓕.Nonempty)
    {L : ℕ} (hL : ∀ S ∈ 𝓕, S.card ≤ L) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |minCost 𝓕 h𝓕 ω - ∫ ω', minCost 𝓕 h𝓕 ω' ∂P|} ≤
      ENNReal.ofReal (2 * exp (-(t ^ 2 / ((4 * exp 1) * (L * M ^ 2 + M * t))))) := by
  by_cases hdeg : L = 0 ∨ M = 0
  · have hzero : minCost 𝓕 h𝓕 =ᵐ[P] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_minCost_le_of_bounded hPF hM hbound hL] with ω hω
      have hLM : (L : ℝ) * M = 0 := by rcases hdeg with h | h <;> simp only [h, Nat.cast_zero, zero_mul, mul_zero]
      rw [hLM] at hω
      exact le_antisymm hω (minCost_nonneg ω)
    have hi : (∫ ω, minCost 𝓕 h𝓕 ω ∂P) = 0 := by rw [integral_congr_ae hzero, integral_zero]
    have hevent : P {ω | t < |minCost 𝓕 h𝓕 ω - ∫ ω', minCost 𝓕 h𝓕 ω' ∂P|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hzero] with ω hω
      simpa only [hi, hω, sub_zero, abs_zero, not_lt] using ht.le
    rw [hevent]
    exact bot_le
  · push Not at hdeg
    exact measure_abs_minCost_sub_gt_le hPF (lt_of_le_of_ne hM hdeg.2.symm) hbound
      𝓕 h𝓕 (Nat.pos_of_ne_zero hdeg.1) hL ht

end AhlbergHoffman.Strict.MI
