/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # A quadratic truncation estimate for the local mean error -/

public section

open MeasureTheory Set ENNReal

namespace AhlbergHoffman.Ordinary.LocalShapeMeanAux

theorem le_threshold_add_sq (x a : ℝ) (ha : 0 < a) :
    x ≤ a + a⁻¹ * x ^ 2 := by
  have hi : 0 < a⁻¹ := inv_pos.mpr ha
  have he : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
  nlinarith [mul_nonneg hi.le (sq_nonneg (x - a))]

theorem lintegral_truncation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f t : Ω → ℝ≥0∞)
    (E : Set Ω) (hE : MeasurableSet E) (e a q M δ : ℝ)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hq : 0 ≤ q) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hgood : ∀ ω, ω ∉ E → f ω ≤ ENNReal.ofReal e)
    (hbad : ∀ ω, ω ∈ E → f ω ≤ ENNReal.ofReal a + ENNReal.ofReal q * t ω ^ 2)
    (hprob : P E ≤ ENNReal.ofReal δ)
    (hmoment : ∫⁻ ω, t ω ^ 2 ∂P ≤ ENNReal.ofReal M) :
    ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (e + a * δ + q * M) := by
  classical
  have hpoint : ∀ ω, f ω ≤ ENNReal.ofReal e +
      E.indicator (fun _ ↦ ENNReal.ofReal a) ω + ENNReal.ofReal q * t ω ^ 2 := by
    intro ω
    by_cases h : ω ∈ E
    · simpa only [Set.indicator_of_mem h, add_assoc] using
        (hbad ω h).trans (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal e from bot_le))
    · simpa only [Set.indicator_of_notMem h, add_zero] using
        (hgood ω h).trans (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal q * t ω ^ 2 from bot_le))
  have hm : Measurable (fun ω ↦ ENNReal.ofReal e +
      E.indicator (fun _ ↦ ENNReal.ofReal a) ω) := by
    have h₁ : Measurable (fun _ : Ω ↦ ENNReal.ofReal e) := measurable_const
    have h₂ : Measurable (E.indicator (fun _ : Ω ↦ ENNReal.ofReal a)) :=
      measurable_const.indicator hE
    exact h₁.add h₂
  calc
    ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal e +
        E.indicator (fun _ ↦ ENNReal.ofReal a) ω + ENNReal.ofReal q * t ω ^ 2 ∂P :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal e + ENNReal.ofReal a * P E +
        ENNReal.ofReal q * ∫⁻ ω, t ω ^ 2 ∂P := by
      rw [lintegral_add_left hm,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hE,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal a * ENNReal.ofReal δ +
        ENNReal.ofReal q * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (e + a * δ + q * M) := by
      rw [ENNReal.ofReal_add (add_nonneg he (mul_nonneg ha hδ)) (mul_nonneg hq hM),
        ENNReal.ofReal_add he (mul_nonneg ha hδ),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hq]

theorem exists_truncation_parameters (M b η : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ η / 3 + (L + b) * δ + M / L ≤ η := by
  let L := (M + 1) / (η / 3)
  have he : 0 < η / 3 := by positivity
  have hL : 0 < L := div_pos (by linarith) he
  let δ := (η / 3) / (L + b + 1)
  have hden : 0 < L + b + 1 := by linarith
  have hδ : 0 < δ := div_pos he hden
  have hML : M / L ≤ η / 3 := by
    apply (div_le_iff₀ hL).mpr
    dsimp [L]
    rw [mul_div_cancel₀ _ he.ne']
    linarith
  have hδb : (L + b) * δ ≤ η / 3 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [he]
  exact ⟨L, δ, hL, hδ, by linarith only [hML, hδb]⟩

end AhlbergHoffman.Ordinary.LocalShapeMeanAux
