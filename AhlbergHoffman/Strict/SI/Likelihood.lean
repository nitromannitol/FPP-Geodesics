/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.OutputLaw

/-! # The exact likelihood of the lowered output -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.SI

theorem withDensity_event_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → ℝ≥0∞) (hd : Measurable d) {A : Set Ω} (hA : MeasurableSet A) :
    (μ.withDensity d) A ^ 2 ≤ μ A * (∫⁻ o, d o ^ 2 ∂μ) := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := A.indicator (fun _ : Ω => (1 : ℝ≥0∞))) (g := d)
    (measurable_const.indicator hA).aemeasurable hd.aemeasurable
  have hleft : (A.indicator (fun _ : Ω => (1 : ℝ≥0∞))) * d = A.indicator d := by
    ext o
    by_cases ho : o ∈ A <;> simp [ho]
  have hpow : (fun o : Ω => (A.indicator (fun _ => (1 : ℝ≥0∞)) o) ^ (2 : ℝ)) =
      A.indicator (fun _ => 1) := by
    ext o
    by_cases ho : o ∈ A <;> simp [ho]
  rw [hleft, lintegral_indicator hA, hpow, lintegral_indicator hA,
    setLIntegral_const, one_mul] at hc
  simp_rw [ENNReal.rpow_two] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at hs
  norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] at hs
  rwa [withDensity_apply _ hA]

/-- Exact product likelihood on the complete changed environment (`si_output_likelihood`).
The hypotheses are the iid law and the two level conditions `aLo < bHi` and
`0 < siLowMass F aLo`. -/
theorem si_output_likelihood_holds (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {bHi aLo : ℝ≥0} (hab : aLo < bHi) (hL : 0 < siLowMass F aLo) :
    si_output_likelihood P F bHi aLo := by
  have hmass : F (Iic aLo) ≠ 0 := by
    intro hzero
    simp only [siLowMass, hzero, ENNReal.toReal_zero, lt_self_iff_false] at hL
  intro E ε _ _ U _ ν _
  dsimp only
  refine ⟨measurable_output bHi E, measurable_likelihood F bHi aLo ε E,
    likelihood_nonneg hab ε E, ae_lowered_le P ν F hab hmass ε E, ?_,
    output_law hPF hab hmass ν ε E, likelihood_second_moment hPF hab hmass ν ε E, ?_, ?_⟩
  · intro z
    refine ⟨fun e he => ?_, rfl⟩
    simp only [siLowered, dite_eq_right he]
  · rw [likelihood_second_moment hPF hab hmass ν ε E]
    exact second_moment_exp_bound F bHi aLo ε E
  · intro A hA
    rw [output_law hPF hab hmass ν ε E]
    refine (withDensity_event_sq_le (P.prod ν) _
      ((measurable_likelihood F bHi aLo ε E).ennreal_ofReal.comp measurable_fst) hA).trans ?_
    simp only [Function.comp_def]
    rw [likelihood_second_moment hPF hab hmass ν ε E, mul_comm]
    exact mul_le_mul' (second_moment_exp_bound F bHi aLo ε E) le_rfl

end AhlbergHoffman.Strict.SI
