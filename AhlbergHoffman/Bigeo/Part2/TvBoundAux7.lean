/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux4

/-!
# Second moment of the one-edge density
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_density_eq_real (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hab : a < b) (hb : ν (Ici b) ≠ 0) (c : ℝ)
    (hc0 : 0 ≤ c) (t : ℝ≥0) :
    tv_density ν a b c t = ENNReal.ofReal
      (if t ≤ a then 1 - c else if b ≤ t then
        1 + c * (ν (Iic a)).toReal / (ν (Ici b)).toReal else 1) := by
  have hpb : 0 < (ν (Ici b)).toReal := ENNReal.toReal_pos hb (measure_ne_top _ _)
  have hcoef : ENNReal.ofReal c * ν (Iic a) * (ν (Ici b))⁻¹ =
      ENNReal.ofReal (c * (ν (Iic a)).toReal / (ν (Ici b)).toReal) := by
    rw [ENNReal.ofReal_div_of_pos hpb, ENNReal.ofReal_mul hc0,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
  unfold tv_density
  by_cases hta : t ≤ a
  · have hbt : t ∉ Ici b := not_le.2 (hta.trans_lt hab)
    rw [ite_eq_left hta, ite_eq_left hta, indicator_of_notMem (show t ∉ Ici b from hbt), mul_zero, add_zero]
  · rw [ite_eq_right hta, ite_eq_right hta]
    by_cases hbt : b ≤ t
    · rw [ite_eq_left hbt, indicator_of_mem (show t ∈ Ici b from hbt), mul_one, hcoef,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    · rw [ite_eq_right hbt, indicator_of_notMem (show t ∉ Ici b from hbt), mul_zero, add_zero, ENNReal.ofReal_one]

theorem tv_density_second_moment (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (a b : ℝ≥0) (hab : a < b) (hb : ν (Ici b) ≠ 0) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫⁻ t, tv_density ν a b c t ^ 2 ∂ν) = ENNReal.ofReal
      (1 + c ^ 2 * ((ν (Iic a)).toReal + (ν (Iic a)).toReal ^ 2 / (ν (Ici b)).toReal)) := by
  let pa := (ν (Iic a)).toReal
  let pb := (ν (Ici b)).toReal
  let pm := (ν (Ioo a b)).toReal
  have hpb : 0 < pb := ENNReal.toReal_pos hb (measure_ne_top _ _)
  have hsplit : (univ : Set ℝ≥0) = Iic a ∪ Ici b ∪ Ioo a b := by
    ext t
    simp only [mem_univ, mem_union, mem_Iic, mem_Ici, mem_Ioo, true_iff]
    by_cases hta : t ≤ a
    · exact Or.inl (Or.inl hta)
    · by_cases hbt : b ≤ t
      · exact Or.inl (Or.inr hbt)
      · exact Or.inr ⟨lt_of_not_ge hta, lt_of_not_ge hbt⟩
  have hd1 : Disjoint (Iic a) (Ici b) :=
    disjoint_left.2 fun _ hta hbt => (not_le_of_gt hab) (hbt.trans hta)
  have hd2 : Disjoint (Iic a ∪ Ici b) (Ioo a b) := by
    rw [disjoint_left]
    rintro t (hta | hbt) ⟨hat, htb⟩
    · exact (not_lt_of_ge hta) hat
    · exact (not_lt_of_ge hbt) htb
  have hmass : pa + pb + pm = 1 := by
    have h : ν (Iic a) + ν (Ici b) + ν (Ioo a b) = 1 := by
      rw [← measure_union hd1 measurableSet_Ici, ← measure_union hd2 measurableSet_Ioo,
        ← hsplit, measure_univ]
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one] at h'
    exact h'
  have hlo : (∫⁻ t in Iic a, tv_density ν a b c t ^ 2 ∂ν) =
      ENNReal.ofReal ((1 - c) ^ 2 * pa) := by
    calc
      _ = ∫⁻ _ in Iic a, ENNReal.ofReal ((1 - c) ^ 2) ∂ν :=
        setLIntegral_congr_fun measurableSet_Iic (fun t ht => by
          rw [tv_density_eq_real ν a b hab hb c hc0 t,
            ite_eq_left (show t ≤ a from ht), ENNReal.ofReal_pow (sub_nonneg.2 hc1)])
      _ = _ := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hhi : (∫⁻ t in Ici b, tv_density ν a b c t ^ 2 ∂ν) =
      ENNReal.ofReal ((1 + c * pa / pb) ^ 2 * pb) := by
    calc
      _ = ∫⁻ _ in Ici b, ENNReal.ofReal ((1 + c * pa / pb) ^ 2) ∂ν :=
        setLIntegral_congr_fun measurableSet_Ici (fun t ht => by
          have hta : ¬t ≤ a := not_le.2 (hab.trans_le ht)
          rw [tv_density_eq_real ν a b hab hb c hc0 t, ite_eq_right hta,
            ite_eq_left (show b ≤ t from ht), ENNReal.ofReal_pow (by positivity)])
      _ = _ := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmid : (∫⁻ t in Ioo a b, tv_density ν a b c t ^ 2 ∂ν) = ENNReal.ofReal pm := by
    calc
      _ = ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) ∂ν :=
        setLIntegral_congr_fun measurableSet_Ioo (fun t ht => by
          rw [tv_density_eq_real ν a b hab hb c hc0 t,
            ite_eq_right (not_le.2 (show a < t from ht.1)),
            ite_eq_right (not_le.2 (show t < b from ht.2)), ENNReal.ofReal_one, one_pow])
      _ = _ := by rw [setLIntegral_const, one_mul, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioo hd2,
    lintegral_union measurableSet_Ici hd1, hlo, hhi, hmid,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (1 - c) ^ 2 * pa + (1 + c * pa / pb) ^ 2 * pb + pm =
    1 + c ^ 2 * (pa + pa ^ 2 / pb)
  have he : pm = 1 - pa - pb := by linarith only [hmass]
  rw [he]
  field_simp
  ring

end AhlbergHoffman.Bigeo.Part2
