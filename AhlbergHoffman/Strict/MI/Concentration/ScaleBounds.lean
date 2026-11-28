/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.ScaleAlgebra

/-! # Uniform bounds at the clipping and restriction scales -/

public noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

theorem measure_scaleRestriction_ne_le {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {a : ℝ≥0} (ha : 0 < a) {K : ℕ} (hK : 1 ≤ K)
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hc : 0 < c)
    (hcoef : (exp 1 - 1) * meanWeight F + 1 ≤ ε * K)
    (hcheap : ∀ z : ℤ × ℤ, z ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      P (cheapPathEvent (scaleClip a z) ε m) ≤ ENNReal.ofReal (C * exp (-c * m)))
    {z : ℤ × ℤ} (hz : z ≠ 0) :
    P {ω | scaleRestriction a K hK z ω ≠ (passageTime (clipConfig (scaleClip a z) ω) 0 z : ℝ)} ≤
      ENNReal.ofReal ((C + 1) * exp (-min (1 / (a : ℝ)) (c * K) * latticeL1 z ^ (3 / 4 : ℝ))) := by
  have hR := one_le_latticeL1 hz
  have haR : (0 : ℝ) < a := ha
  have hM : 0 < scaleClip a z := ha.trans_le (scaleClip_ge a hz)
  obtain ⟨γ, _, hsel⟩ := exists_measurable_selected_geodesic hPF hAtom
    (show (0 : ℝ≥0∞) < scaleClip a z by exact_mod_cast hM) 0 z
  have hb := measure_restrictedClippedTime_ne_le hPF hF hM hε (hcheap z hz)
    (distance_le_scaleLength hK z) hsel
  have hcoord := scale_restriction_coord_exponent (a := (a : ℝ)) haR hR hcoef
  have hN : (scaleLength K z : ℝ) = K * latticeL1 z := coe_scaleLength K z
  have hco : -ε * (scaleLength K z : ℝ) / scaleClip a z +
      (exp 1 - 1) * meanWeight F * latticeL1 z / scaleClip a z ≤
      -min (1 / (a : ℝ)) (c * K) * latticeL1 z ^ (3 / 4 : ℝ) := by
    change -ε * (scaleLength K z : ℝ) / ((a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ)) +
      (exp 1 - 1) * meanWeight F * latticeL1 z / ((a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ)) ≤ _
    rw [hN]
    refine hcoord.trans ?_
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg (by linarith only [hR]) _)
  have hch : -c * ((scaleLength K z : ℝ) + 1) ≤
      -min (1 / (a : ℝ)) (c * K) * latticeL1 z ^ (3 / 4 : ℝ) := by
    have hpow : latticeL1 z ^ (3 / 4 : ℝ) ≤ latticeL1 z := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hCK : 0 ≤ c * (K : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
    have hd := min_le_right (1 / (a : ℝ)) (c * K)
    have hmul := mul_le_mul_of_nonneg_left hpow hCK
    have hm := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (by linarith only [hR]) (3 / 4 : ℝ))
    rw [hN]
    nlinarith only [hmul, hm, hc]
  refine hb.trans ?_
  calc
    _ ≤ ENNReal.ofReal (exp (-min (1 / (a : ℝ)) (c * K) * latticeL1 z ^ (3 / 4 : ℝ))) +
        ENNReal.ofReal (C * exp (-min (1 / (a : ℝ)) (c * K) * latticeL1 z ^ (3 / 4 : ℝ))) :=
      add_le_add (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hco))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hch) hC))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (mul_nonneg hC (exp_pos _).le)]; congr 1; ring

theorem exists_scaleRestriction_mean_bound {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    {a : ℝ≥0} {K : ℕ} (hK : 1 ≤ K) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hbad : ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | scaleRestriction a K hK z ω ≠ (passageTime (clipConfig (scaleClip a z) ω) 0 z : ℝ)} ≤
        ENNReal.ofReal (C * exp (-c * latticeL1 z ^ (3 / 4 : ℝ)))) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      0 ≤ (∫ ω, scaleRestriction a K hK z ω ∂P) - meanClippedPassageTime P (scaleClip a z) z ∧
      (∫ ω, scaleRestriction a K hK z ω ∂P) - meanClippedPassageTime P (scaleClip a z) z ≤ D := by
  obtain ⟨B, hB, hbound⟩ := exists_rpow_exp_bound (5 / 4 : ℝ) (by norm_num : (0 : ℝ) < 3 / 4) hc
  refine ⟨(a : ℝ) * C * B + 1, by positivity, fun z hz => ?_⟩
  have h := integral_restrictedClippedTime_sub_le hPF hF (scaleClip a z) z
    (scaleLength K z) (distance_le_scaleLength hK z)
  refine ⟨h.1, h.2.trans ?_⟩
  have hprob := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (exp_pos _).le) (hbad z hz)
  have hRpos : 0 < latticeL1 z := zero_lt_one.trans_le (one_le_latticeL1 hz)
  have hbR : latticeL1 z ^ (5 / 4 : ℝ) * exp (-c * latticeL1 z ^ (3 / 4 : ℝ)) ≤ B := by
    rw [← l1Dist_toVertex]
    exact hbound _
  have hid : (scaleClip a z : ℝ) * latticeL1 z = (a : ℝ) * latticeL1 z ^ (5 / 4 : ℝ) := by
    change (a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ) * latticeL1 z = _
    calc _ = (a : ℝ) * (latticeL1 z ^ (1 / 4 : ℝ) * latticeL1 z ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hRpos]; norm_num
  calc
    _ ≤ (scaleClip a z : ℝ) * latticeL1 z * (C * exp (-c * latticeL1 z ^ (3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hprob (mul_nonneg (NNReal.coe_nonneg _) hRpos.le)
    _ = (a : ℝ) * C * (latticeL1 z ^ (5 / 4 : ℝ) * exp (-c * latticeL1 z ^ (3 / 4 : ℝ))) := by rw [hid]; ring
    _ ≤ (a : ℝ) * C * B := mul_le_mul_of_nonneg_left hbR (mul_nonneg a.coe_nonneg hC.le)
    _ ≤ _ := le_add_of_nonneg_right (by norm_num)

theorem measure_scaleRestriction_deviation_le {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {a : ℝ≥0} (ha : 0 < a) {K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) {z : ℤ × ℤ} (hz : z ≠ 0) :
    P {ω | latticeL1 z ^ chi1 p < |scaleRestriction a K hK z ω - ∫ ω', scaleRestriction a K hK z ω' ∂P|} ≤
      ENNReal.ofReal (2 * exp (-(1 / ((4 * exp 1) * ((K : ℝ) * (a : ℝ) ^ 2 + a))) *
        latticeL1 z ^ (1 / 4 : ℝ))) := by
  have hR := one_le_latticeL1 hz
  have hRpos : 0 < latticeL1 z := zero_lt_one.trans_le hR
  have ht := Real.rpow_pos_of_pos hRpos (chi1 p)
  have h := measure_restrictedClippedTime_deviation_le hPF (scaleClip a z) z (scaleLength K z)
    (distance_le_scaleLength hK z) ht
  have hKreal : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_one.trans_le hK
  have he := scale_concentration_exponent (a := (a : ℝ)) ha hKreal hR hp hp₂
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)))
  rw [coe_scaleLength]
  change -((latticeL1 z ^ chi1 p) ^ 2 /
    ((4 * exp 1) * (K * latticeL1 z * ((a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ)) ^ 2 +
      ((a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ)) * latticeL1 z ^ chi1 p))) ≤ _
  simpa only [neg_mul] using neg_le_neg he

end AhlbergHoffman.Strict.MI
