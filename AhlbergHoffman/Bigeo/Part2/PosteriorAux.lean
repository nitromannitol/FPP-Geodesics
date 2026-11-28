/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux6
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux7

/-!
# One-coordinate identities for the Bernoulli posterior

All identities in this module are proved directly from the triple product measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- The joint law of a raised value and a successful raise. -/
theorem posterior_success_law (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (c : ℝ) (hc1 : c ≤ 1) :
    ((ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b)))).restrict
      {t | t.1 ≤ a ∧ t.2.1 ≤ c}).map (tv_raise a c) =
      (ENNReal.ofReal c * ν (Iic a)) • cond ν (Ici b) := by
  ext T hT
  rw [Measure.map_apply (tv_raise_measurable a c) hT,
    Measure.restrict_apply ((tv_raise_measurable a c) hT)]
  have heq : tv_raise a c ⁻¹' T ∩ {t | t.1 ≤ a ∧ t.2.1 ≤ c} =
      Iic a ×ˢ (Iic c ×ˢ T) := by
    ext t
    by_cases hx : t.1 ≤ a <;> by_cases hu : t.2.1 ≤ c <;>
      simp [tv_raise, hx, hu]
  rw [heq, Measure.prod_prod, Measure.prod_prod, tv_uniform_Iic c hc1,
    Measure.smul_apply, smul_eq_mul]
  ring

/-- Multiplication of the proposed posterior by the observed-value density. -/
theorem posterior_density_mul (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hab : a < b) (hb : ν (Ici b) ≠ 0)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c * (ν (Iic a)).toReal = d) (t : ℝ≥0) :
    tv_density ν a b c t *
        ENNReal.ofReal (if b ≤ t then d / ((ν (Ici b)).toReal + d) else 0) =
      ENNReal.ofReal c * ν (Iic a) * (ν (Ici b))⁻¹ *
        (Ici b).indicator (fun _ => 1) t := by
  have hpb : 0 < (ν (Ici b)).toReal := ENNReal.toReal_pos hb (measure_ne_top _ _)
  have hcoef : ENNReal.ofReal c * ν (Iic a) * (ν (Ici b))⁻¹ =
      ENNReal.ofReal (c * (ν (Iic a)).toReal / (ν (Ici b)).toReal) := by
    rw [ENNReal.ofReal_div_of_pos hpb, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
  by_cases hbt : b ≤ t
  · have hat : ¬t ≤ a := not_le.2 (hab.trans_le hbt)
    rw [tv_density_eq_real ν a b hab hb c hc t, ite_eq_right hat, ite_eq_left hbt,
      ite_eq_left hbt, indicator_of_mem (show t ∈ Ici b from hbt), mul_one, hcoef,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + c * (ν (Iic a)).toReal / (ν (Ici b)).toReal)]
    congr 1
    rw [hcd]
    have hsum : (ν (Ici b)).toReal + d ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hpb hd)
    field_simp
  · rw [ite_eq_right hbt, ENNReal.ofReal_zero, mul_zero,
      indicator_of_notMem (show t ∉ Ici b from hbt), mul_zero]

/-- The successful-raise joint law is the observed law weighted by its posterior. -/
theorem posterior_success_measure (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hab : a < b) (hb : ν (Ici b) ≠ 0)
    (c d : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (hcd : c * (ν (Iic a)).toReal = d) :
    ((ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b)))).restrict
      {t | t.1 ≤ a ∧ t.2.1 ≤ c}).map (tv_raise a c) =
      ((ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b)))).map
        (tv_raise a c)).withDensity
          (fun t => ENNReal.ofReal (if b ≤ t then d / ((ν (Ici b)).toReal + d) else 0)) := by
  have hm : Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal (if b ≤ t then d / ((ν (Ici b)).toReal + d) else 0)) :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).ennreal_ofReal
  rw [posterior_success_law ν a b c hc1, tv_map_raise ν a b hb c hc hc1,
    ← withDensity_mul ν (tv_density_measurable ν a b c) hm]
  have heq : (tv_density ν a b c * (fun t => ENNReal.ofReal
      (if b ≤ t then d / ((ν (Ici b)).toReal + d) else 0))) =
      fun t => (ENNReal.ofReal c * ν (Iic a) * (ν (Ici b))⁻¹) *
        (Ici b).indicator (fun _ => 1) t := by
    funext t
    exact posterior_density_mul ν a b hab hb c d hc hd hcd t
  rw [heq]
  ext T hT
  rw [Measure.smul_apply, smul_eq_mul, cond_apply measurableSet_Ici,
    withDensity_apply _ hT,
    lintegral_const_mul _ (measurable_const.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, setLIntegral_const, one_mul,
    Measure.restrict_apply measurableSet_Ici]
  ring

/-- One-coordinate integral form of the successful-raise posterior identity. -/
theorem posterior_success_integral (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hab : a < b) (hb : ν (Ici b) ≠ 0)
    (c d : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (hcd : c * (ν (Iic a)).toReal = d) (T : Set ℝ≥0) (hT : MeasurableSet T) :
    (∫⁻ t in tv_raise a c ⁻¹' T,
      {t | t.1 ≤ a ∧ t.2.1 ≤ c}.indicator (fun _ => (1 : ℝ≥0∞)) t
      ∂ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b)))) =
    ∫⁻ t in tv_raise a c ⁻¹' T,
      ENNReal.ofReal (if b ≤ tv_raise a c t then d / ((ν (Ici b)).toReal + d) else 0)
      ∂ν.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (cond ν (Ici b))) := by
  have hm : Measurable (fun t : ℝ≥0 =>
      ENNReal.ofReal (if b ≤ t then d / ((ν (Ici b)).toReal + d) else 0)) :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).ennreal_ofReal
  have hξ : MeasurableSet {t : ℝ≥0 × ℝ × ℝ≥0 | t.1 ≤ a ∧ t.2.1 ≤ c} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
  have h := congrArg (fun m : Measure ℝ≥0 => m T)
    (posterior_success_measure ν a b hab hb c d hc hc1 hd hcd)
  rw [Measure.map_apply (tv_raise_measurable a c) hT,
    Measure.restrict_apply ((tv_raise_measurable a c) hT),
    withDensity_apply _ hT, setLIntegral_map hT hm (tv_raise_measurable a c)] at h
  rw [lintegral_indicator hξ, setLIntegral_const, one_mul, Measure.restrict_apply hξ,
    inter_comm]
  exact h

/-- The complementary posterior identity follows by cancellation in a finite measure. -/
theorem posterior_complement_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E B : Set X) (hE : MeasurableSet E)
    (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (h : (∫⁻ x in B, E.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν) =
      ∫⁻ x in B, ENNReal.ofReal (g x) ∂ν) :
    (∫⁻ x in B, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν) =
      ∫⁻ x in B, ENNReal.ofReal (1 - g x) ∂ν := by
  have hsum₁ : (fun x => E.indicator (fun _ => (1 : ℝ≥0∞)) x +
      Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x) = fun _ => 1 := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  have hsum₂ : (fun x => ENNReal.ofReal (g x) + ENNReal.ofReal (1 - g x)) =
      fun _ => 1 := by
    funext x
    rw [← ENNReal.ofReal_add (hg0 x) (sub_nonneg.2 (hg1 x)), add_sub_cancel,
      ENNReal.ofReal_one]
  have hfin : (∫⁻ x in B, ENNReal.ofReal (g x) ∂ν) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun x => by
        exact (ENNReal.ofReal_le_ofReal (hg1 x)).trans_eq ENNReal.ofReal_one
      _ < ⊤ := by simp
  apply (ENNReal.add_right_inj hfin).1
  calc
    _ = (∫⁻ x in B, E.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν) +
        ∫⁻ x in B, Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by rw [h]
    _ = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂ν := by
      rw [← lintegral_add_left (measurable_const.indicator hE), hsum₁]
    _ = _ := by rw [← lintegral_add_left hg.ennreal_ofReal, hsum₂]

end AhlbergHoffman.Bigeo.Part2
