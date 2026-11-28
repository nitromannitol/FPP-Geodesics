/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.Density

/-!
# The second moment of the density and the change of measure

* `lintegral_Lden_sq`: `∫ Lden² dF = 1 + ε² (p_H + p_H² / p_L)`;
* `measure_lowered_le` (with Cauchy–Schwarz): for a finite index set `T` and a
  measurable set `A` of configurations on `T`, the product of the lowered laws gives `A` mass at
  most `P(A)^{1/2} (1 + ε² κ)^{|T|/2}`, where `P` is the product of `F`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F] {bHi aLo : ℝ≥0} (ε : I)

theorem lintegral_Lden (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0) :
    ∫⁻ t, Lden F bHi aLo ε t ∂F = 1 := by
  have h := congrArg (fun m : Measure ℝ≥0 => m univ) (map_lower ε hab hL)
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  have : IsProbabilityMeasure (auxLaw F aLo ε) := by unfold auxLaw; infer_instance
  rw [Measure.map_apply (measurable_lower bHi aLo) MeasurableSet.univ, preimage_univ,
    measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

/-- The constant `κ = p_H + p_H² / p_L`. -/
noncomputable def kappa (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) : ℝ :=
  (F (Ioi bHi)).toReal + (F (Ioi bHi)).toReal ^ 2 / (F (Iic aLo)).toReal

/-- **The second moment of the density**: `∫ Lden² dF = 1 + ε² (p_H + p_H² / p_L)`. -/
theorem lintegral_Lden_sq (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0) :
    ∫⁻ t, Lden F bHi aLo ε t ^ 2 ∂F = ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * kappa F bHi aLo) := by
  set pH := (F (Ioi bHi)).toReal with hpH
  set pL := (F (Iic aLo)).toReal with hpL
  set pM := (F (Ioc aLo bHi)).toReal with hpM
  have hpLpos : 0 < pL := ENNReal.toReal_pos hL (measure_ne_top _ _)
  -- split the integral
  have hsplit : (univ : Set ℝ≥0) = Ioi bHi ∪ Iic aLo ∪ Ioc aLo bHi := by
    ext t
    simp only [mem_univ, mem_union, mem_Ioi, mem_Iic, mem_Ioc, true_iff]
    by_cases h1 : bHi < t
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ aLo
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_le.1 h2, not_lt.1 h1⟩
  have hd3 : Disjoint (Ioi bHi) (Iic aLo) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd (lt_of_le_of_lt h2 hab) (not_lt.2 h1.le)
  have hd4 : Disjoint (Ioi bHi ∪ Iic aLo) (Ioc aLo bHi) := by
    rw [Set.disjoint_left]; rintro t (h1 | h1) ⟨h2, h3⟩
    · exact absurd h3 (not_le.2 h1)
    · exact absurd h2 (not_lt.2 h1)
  have hsum : pH + pL + pM = 1 := by
    have h1 : F (Ioi bHi) + F (Iic aLo) + F (Ioc aLo bHi) = 1 := by
      rw [← measure_union hd3 measurableSet_Iic, ← measure_union hd4 measurableSet_Ioc,
        ← hsplit, measure_univ]
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_one] at this
  rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioc hd4,
    lintegral_union measurableSet_Iic hd3]
  have c1 : ∫⁻ t in Ioi bHi, Lden F bHi aLo ε t ^ 2 ∂F =
      ENNReal.ofReal ((1 - ε) ^ 2 * pH) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => ENNReal.ofReal ((1 - ε) ^ 2))
      fun t ht => ?_, setLIntegral_const, hpH, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [Lden, mem_Ioi.1 ht, ite_true]
    have e : ENNReal.ofReal (1 - (ε : ℝ)) = ((unitInterval.toNNReal (σ ε) : ℝ≥0) : ℝ≥0∞) := by
      rw [← unitInterval.coe_symm_eq]
      exact ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal (σ ε))
    rw [← e, ← ENNReal.ofReal_pow (by linarith [unitInterval.le_one ε])]
  have c2 : ∫⁻ t in Iic aLo, Lden F bHi aLo ε t ^ 2 ∂F =
      ENNReal.ofReal ((1 + ε * pH / pL) ^ 2 * pL) := by
    rw [setLIntegral_congr_fun measurableSet_Iic
      (g := fun _ => ENNReal.ofReal ((1 + ε * pH / pL) ^ 2)) fun t ht => ?_, setLIntegral_const,
      hpL, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h1 : ¬ bHi < t := not_lt.2 ((mem_Iic.1 ht).trans hab.le)
    simp only [Lden, h1, mem_Iic.1 ht, ite_true, ite_false]
    have hε0 : (0 : ℝ) ≤ ε := unitInterval.nonneg ε
    have e : ENNReal.ofReal (1 + ε * pH / pL) =
        1 + (unitInterval.toNNReal ε : ℝ≥0∞) * F (Ioi bHi) * (F (Iic aLo))⁻¹ := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos hpLpos, ENNReal.ofReal_mul hε0,
        hpH, hpL, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
      congr 3
      exact ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal ε)
    rw [← e, ← ENNReal.ofReal_pow (by positivity)]
  have c3 : ∫⁻ t in Ioc aLo bHi, Lden F bHi aLo ε t ^ 2 ∂F = ENNReal.ofReal pM := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 1) fun t ht => ?_,
      setLIntegral_const, one_mul, hpM, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h1 : ¬ bHi < t := not_lt.2 ht.2
    have h2 : ¬ t ≤ aLo := not_le.2 ht.1
    simp [Lden, h1, h2]
  rw [c1, c2, c3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [kappa, ← hpH, ← hpL]
  field_simp
  have hpM' : pM = 1 - pH - pL := by linarith
  rw [hpM']
  ring

/-- **The change of measure**, with Cauchy–Schwarz. -/
theorem measure_lowered_le {T : Type*} [Fintype T] (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    {A : Set (T → ℝ≥0)} (hA : MeasurableSet A) :
    Measure.pi (fun _ : T => F.withDensity (Lden F bHi aLo ε)) A ≤
      (Measure.pi (fun _ : T => F) A) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * kappa F bHi aLo) ^ Fintype.card T) ^ (1 / 2 : ℝ) := by
  have hm := measurable_Lden F bHi aLo ε
  rw [pi_withDensity F _ hm (lintegral_Lden ε hab hL), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  have hD : Measurable fun y : T → ℝ≥0 => ∏ i, Lden F bHi aLo ε (y i) :=
    Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  have e : A.indicator (fun y : T → ℝ≥0 => ∏ i, Lden F bHi aLo ε (y i)) =
      (A.indicator fun _ => (1 : ℝ≥0∞)) * fun y => ∏ i, Lden F bHi aLo ε (y i) := by
    ext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [e]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    (measurable_const.indicator hA).aemeasurable hD.aemeasurable).trans ?_
  gcongr
  · have : (fun y : T → ℝ≥0 => (A.indicator (fun _ => (1 : ℝ≥0∞)) y) ^ (2 : ℝ)) =
        A.indicator fun _ => 1 := by
      ext y; by_cases hy : y ∈ A <;> simp [hy]
    rw [this, lintegral_indicator hA, setLIntegral_const, one_mul]
  · have : (fun y : T → ℝ≥0 => (∏ i, Lden F bHi aLo ε (y i)) ^ (2 : ℝ)) =
        fun y => ∏ i, Lden F bHi aLo ε (y i) ^ 2 := by
      ext y
      rw [ENNReal.rpow_two, Finset.prod_pow]
    rw [this, lintegral_pi_prod F (fun _ t => Lden F bHi aLo ε t ^ 2)
      (fun _ => hm.pow_const 2) Finset.univ, lintegral_Lden_sq ε hab hL, Finset.prod_const,
      Finset.card_univ]

end AhlbergHoffman.R413
