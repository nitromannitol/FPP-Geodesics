/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.Scaling

/-! # The exponents in the asymmetric-tail argument -/

public section

open Real

namespace AhlbergHoffman.Strict.MI

theorem radius_div_scaleClip {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    R / (a * R ^ (1 / 4 : ℝ)) = (1 / a) * R ^ (3 / 4 : ℝ) := by
  have hid : R ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) = R := by
    rw [← Real.rpow_add hR]
    norm_num
  apply (div_eq_iff (mul_ne_zero ha.ne' (Real.rpow_pos_of_pos hR _).ne')).mpr
  calc
    R = R ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := hid.symm
    _ = _ := by field_simp

theorem scale_restriction_coord_exponent {a R ε K b : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    (hcoef : b + 1 ≤ ε * K) :
    -ε * (K * R) / (a * R ^ (1 / 4 : ℝ)) + b * R / (a * R ^ (1 / 4 : ℝ)) ≤
      -(1 / a) * R ^ (3 / 4 : ℝ) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hden : 0 < a * R ^ (1 / 4 : ℝ) := mul_pos ha (Real.rpow_pos_of_pos hRpos _)
  calc
    _ = (-ε * K + b) * R / (a * R ^ (1 / 4 : ℝ)) := by ring
    _ ≤ -R / (a * R ^ (1 / 4 : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcoef) hRpos.le]
    _ = _ := by rw [neg_div, radius_div_scaleClip ha hRpos, neg_mul]

theorem scale_concentration_exponent {a K R p : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hR : 1 ≤ R) (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    (1 / ((4 * exp 1) * (K * a ^ 2 + a))) * R ^ (1 / 4 : ℝ) ≤
      (R ^ chi1 p) ^ 2 /
        ((4 * exp 1) * (K * R * (a * R ^ (1 / 4 : ℝ)) ^ 2 +
          (a * R ^ (1 / 4 : ℝ)) * R ^ chi1 p)) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hR0 := hRpos.le
  have hchi : chi1 p ≤ 1 := by unfold chi1; linarith only [hp]
  have hpow : (R ^ (1 / 4 : ℝ)) ^ 2 = R ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hR0]
    norm_num
  have hprod : R * R ^ (1 / 2 : ℝ) = R ^ (3 / 2 : ℝ) := by
    calc R * R ^ (1 / 2 : ℝ) = R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hRpos]; norm_num
  have hsmall : R ^ (1 / 4 : ℝ) * R ^ chi1 p ≤ R ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hRpos]
    apply Real.rpow_le_rpow_of_exponent_le hR
    linarith only [hchi]
  have hd : (4 * exp 1) * (K * R * (a * R ^ (1 / 4 : ℝ)) ^ 2 +
        (a * R ^ (1 / 4 : ℝ)) * R ^ chi1 p) ≤
      ((4 * exp 1) * (K * a ^ 2 + a)) * R ^ (3 / 2 : ℝ) := by
    rw [mul_pow, hpow]
    have hid : K * R * (a ^ 2 * R ^ (1 / 2 : ℝ)) = K * a ^ 2 * R ^ (3 / 2 : ℝ) := by
      rw [← hprod]; ring
    rw [hid]
    have h := mul_le_mul_of_nonneg_left hsmall ha.le
    nlinarith only [mul_nonneg (exp_pos 1).le (sub_nonneg.mpr h)]
  have hdenpos : 0 < (4 * exp 1) * (K * R * (a * R ^ (1 / 4 : ℝ)) ^ 2 +
      (a * R ^ (1 / 4 : ℝ)) * R ^ chi1 p) := by positivity
  have hB : 0 < (4 * exp 1) * (K * a ^ 2 + a) := by positivity
  have heq : (R ^ chi1 p) ^ 2 / (((4 * exp 1) * (K * a ^ 2 + a)) * R ^ (3 / 2 : ℝ)) =
      (1 / ((4 * exp 1) * (K * a ^ 2 + a))) * R ^ (2 * chi1 p - 3 / 2) := by
    rw [← Real.rpow_mul_natCast hR0, Nat.cast_ofNat, mul_comm (chi1 p) (2 : ℝ),
      Real.rpow_sub hRpos]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have he : (1 / 4 : ℝ) ≤ 2 * chi1 p - 3 / 2 := by unfold chi1; linarith only [hp₂]
  calc
    _ ≤ (1 / ((4 * exp 1) * (K * a ^ 2 + a))) * R ^ (2 * chi1 p - 3 / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR he) (one_div_pos.mpr hB).le
    _ = _ := heq.symm
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hdenpos hd

end AhlbergHoffman.Strict.MI
