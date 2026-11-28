/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Coupling
import Mathlib.Basic.ENNReal.BigOperators

/-! # The likelihood of the lowering and its exact second moment

The generic finite-product calculations are the lowering lemmas of `R413`,
with all separation and positive-mass hypotheses retained.
-/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Strict.SI

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F] {bHi aLo : ℝ≥0}

omit [IsProbabilityMeasure F] in
theorem edge_likelihood_nonneg (hab : aLo < bHi) (ε : I) (t : ℝ≥0) :
    0 ≤ siEdgeLikelihood F bHi aLo ε t := by
  by_cases hh : bHi < t
  · have hl : ¬t ≤ aLo := not_le_of_gt (hab.trans hh)
    simp only [siEdgeLikelihood, ite_eq_left hh, ite_eq_right hl, mul_zero, zero_sub, mul_neg,
      mul_one, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (unitInterval.le_one ε)
  · by_cases hl : t ≤ aLo
    · simp only [siEdgeLikelihood, ite_eq_right hh, ite_eq_left hl, mul_one, sub_zero]
      exact add_nonneg zero_le_one (mul_nonneg (unitInterval.nonneg ε)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    · simp only [siEdgeLikelihood, ite_eq_right hh, ite_eq_right hl, mul_zero, sub_self, add_zero,
        zero_le_one]

theorem measurable_edge_likelihood (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : I) :
    Measurable (siEdgeLikelihood F bHi aLo ε) := by
  unfold siEdgeLikelihood
  exact measurable_const.add (measurable_const.mul
    ((measurable_const.mul (Measurable.ite measurableSet_Iic measurable_const measurable_const)).sub
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)))

theorem measurable_likelihood (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : I) (E : Finset Edge) :
    Measurable (siLikelihood F bHi aLo ε E) :=
  Finset.measurable_prod _ fun e _ =>
    (measurable_edge_likelihood F bHi aLo ε).comp (measurable_pi_apply e)

omit [IsProbabilityMeasure F] in
theorem likelihood_nonneg (hab : aLo < bHi) (ε : I) (E : Finset Edge) (ω : Config) :
    0 ≤ siLikelihood F bHi aLo ε E ω :=
  Finset.prod_nonneg fun _ _ => edge_likelihood_nonneg hab ε _

theorem ofReal_edge_likelihood (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (ε : I) (t : ℝ≥0) :
    ENNReal.ofReal (siEdgeLikelihood F bHi aLo ε t) = R413.Lden F bHi aLo ε t := by
  have hε0 := unitInterval.nonneg ε
  by_cases hh : bHi < t
  · have hl : ¬t ≤ aLo := not_le_of_gt (hab.trans hh)
    simp only [siEdgeLikelihood, R413.Lden, ite_eq_left hh, ite_eq_right hl, mul_zero, zero_sub,
      mul_neg, mul_one, ← sub_eq_add_neg]
    rw [← unitInterval.coe_symm_eq]
    exact ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal (σ ε))
  · by_cases hl : t ≤ aLo
    · simp only [siEdgeLikelihood, R413.Lden, ite_eq_right hh, ite_eq_left hl, mul_one, sub_zero]
      have hpL : 0 < (F (Iic aLo)).toReal :=
        ENNReal.toReal_pos hL (measure_ne_top _ _)
      change ENNReal.ofReal (1 + (ε : ℝ) * ((F (Ioi bHi)).toReal /
        (F (Iic aLo)).toReal)) = _
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hε0 (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)), ENNReal.ofReal_one,
        ENNReal.ofReal_mul hε0,
        ENNReal.ofReal_div_of_pos hpL,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv, mul_assoc]
      congr 2
      exact ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal ε)
    · simp only [siEdgeLikelihood, R413.Lden, ite_eq_right hh, ite_eq_right hl, mul_zero,
        sub_self, add_zero, ENNReal.ofReal_one]

theorem ofReal_likelihood (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (ε : I) (E : Finset Edge) (ω : Config) :
    ENNReal.ofReal (siLikelihood F bHi aLo ε E ω) =
      ∏ e : ↥E, R413.Lden F bHi aLo ε (ω e) := by
  rw [siLikelihood, ENNReal.ofReal_prod_of_nonneg
    (fun e _ => edge_likelihood_nonneg hab ε (ω e))]
  simp_rw [ofReal_edge_likelihood hab hL]
  exact (E.prod_coe_sort _).symm

theorem likelihood_second_moment {P : Measure Config} [IsProbabilityMeasure P]
    (hPF : IsIIDWeights P F) (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (ε : I) (E : Finset Edge) :
    (∫⁻ o : Config × U, ENNReal.ofReal (siLikelihood F bHi aLo ε E o.1) ^ 2 ∂P.prod ν) =
      ENNReal.ofReal ((1 + siChiSquare F bHi aLo * (ε : ℝ) ^ 2) ^ E.card) := by
  have hinside := (hPF.1.precomp (g := fun e : ↥E => (e : Edge)) Subtype.val_injective).hasLaw_pi
    (fun e : ↥E => hPF.2 e)
  have hmp : MeasurePreserving (fun o : Config × U => fun e : ↥E => o.1 e)
      (P.prod ν) (Measure.pi fun _ : ↥E => F) :=
    (show MeasurePreserving (fun ω : Config => fun e : ↥E => ω e) P
        (Measure.pi fun _ : ↥E => F) from
      ⟨measurable_pi_iff.2 fun _ => measurable_pi_apply _, hinside.map_eq⟩).comp
        measurePreserving_fst
  have hm : Measurable (fun y : ↥E → ℝ≥0 => ∏ e, R413.Lden F bHi aLo ε (y e) ^ 2) :=
    Finset.measurable_prod _ fun e _ =>
      ((R413.measurable_Lden F bHi aLo ε).comp (measurable_pi_apply e)).pow_const 2
  simp_rw [ofReal_likelihood hab hL, ← Finset.prod_pow]
  rw [hmp.lintegral_comp hm,
    R413.lintegral_pi_prod F (fun _ t => R413.Lden F bHi aLo ε t ^ 2)
      (fun _ => (R413.measurable_Lden F bHi aLo ε).pow_const 2),
    R413.lintegral_Lden_sq ε hab hL, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, ← ENNReal.ofReal_pow (by unfold R413.kappa; positivity)]
  congr 1
  unfold siChiSquare siHighMass siLowMass R413.kappa
  ring

theorem second_moment_exp_bound (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : I) (E : Finset Edge) :
    ENNReal.ofReal ((1 + siChiSquare F bHi aLo * (ε : ℝ) ^ 2) ^ E.card) ≤
      ENNReal.ofReal (Real.exp (siChiSquare F bHi aLo * E.card * (ε : ℝ) ^ 2)) := by
  apply ENNReal.ofReal_le_ofReal
  have hx : 0 ≤ siChiSquare F bHi aLo * (ε : ℝ) ^ 2 := by
    unfold siChiSquare siHighMass siLowMass
    positivity
  calc (1 + siChiSquare F bHi aLo * (ε : ℝ) ^ 2) ^ E.card
      ≤ Real.exp (siChiSquare F bHi aLo * (ε : ℝ) ^ 2) ^ E.card :=
        pow_le_pow_left₀ (add_nonneg zero_le_one hx)
          (by simpa only [add_comm] using
            (Real.add_one_le_exp (siChiSquare F bHi aLo * (ε : ℝ) ^ 2))) _
    _ = Real.exp (siChiSquare F bHi aLo * E.card * (ε : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end AhlbergHoffman.Strict.SI
