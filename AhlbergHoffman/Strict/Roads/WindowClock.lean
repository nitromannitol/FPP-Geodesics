/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowVertices
public import AhlbergHoffman.Strict.Roads.Tracking

/-! # Nominal times of the rounded record endpoints

Tracking bounds the nominal time
spent traversing one edge, even for a continuous clock with pauses. Thus
rounding both cuts adds only a controlled nominal error.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem clock_bounds_of_rounded_cuts (R : ParametrizedWalk) {δ a b : ℝ}
    (hstep : ∀ i : ℤ, R.1.2 (i + 1) - R.1.2 i ≤ δ)
    {i : ℤ} (hi0 : ⌊cutParameter R a⌋ ≤ i) (hi1 : i ≤ ⌈lastParameter R b⌉) :
    a - δ ≤ R.1.2 i ∧ R.1.2 i ≤ b + δ := by
  have hleft : a ≤ R.1.2 (⌊cutParameter R a⌋ + 1 : ℤ) := by
    calc a = R.1.2 (cutParameter R a) := (clock_cutParameter R a).symm
         _ ≤ _ := ?_
    apply clock_monotone R
    push_cast
    exact (Int.lt_floor_add_one (cutParameter R a)).le
  have hright : R.1.2 (⌈lastParameter R b⌉ - 1 : ℤ) ≤ b := by
    calc _ ≤ R.1.2 (lastParameter R b) := ?_
         _ = b := clock_lastParameter R b
    apply clock_monotone R
    have hh := Int.ceil_lt_add_one (lastParameter R b)
    push_cast
    linarith only [hh]
  have hmono0 := clock_monotone R (show (⌊cutParameter R a⌋ : ℝ) ≤ i by exact_mod_cast hi0)
  have hmono1 := clock_monotone R (show (i : ℝ) ≤ ⌈lastParameter R b⌉ by exact_mod_cast hi1)
  have hs0 := hstep ⌊cutParameter R a⌋
  have hs1 := hstep (⌈lastParameter R b⌉ - 1)
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel] at hs1
  simp only [Int.cast_sub, Int.cast_one] at hright
  simp only [Int.cast_add, Int.cast_one] at hleft
  constructor <;> linarith only [hleft, hright, hmono0, hmono1, hs0, hs1]

theorem clock_step_le_of_tracking (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d offset : Plane) {n r : ℝ}
    (hn : 0 < n) (c : Fin 2) (hd : frame d c = 1)
    (hR : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint R u - (offset + R.1.2 u • d))‖ ≤ r)
    (i : ℤ) : R.1.2 (i + 1) - R.1.2 i ≤ 2*r + ‖frame.toContinuousLinearMap‖ / n := by
  have he (j : ℤ) : |frame (toPlane (R.1.1 j)) c / n - frame offset c - R.1.2 j| ≤ r := by
    have hh := (norm_le_pi_norm (frame ((1/n) • walkPoint R j -
      (offset + R.1.2 j • d))) c).trans (hR j)
    simpa only [walkPoint_int, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hd, mul_one, Real.norm_eq_abs, one_div,
      ← div_eq_inv_mul, sub_sub] using hh
  have hp : |frame (toPlane (R.1.1 (i+1))) c / n - frame (toPlane (R.1.1 i)) c / n| ≤
      ‖frame.toContinuousLinearMap‖ / n := by
    have hh := (norm_le_pi_norm (frame (toPlane (R.1.1 (i+1)) - toPlane (R.1.1 i))) c).trans
      (frame.toContinuousLinearMap.le_opNorm _)
    rw [norm_toPlane_sub_of_adj (R.2.1 i), mul_one] at hh
    have hh' := div_le_div_of_nonneg_right hh hn.le
    simpa only [map_sub, Pi.sub_apply, Real.norm_eq_abs, ← sub_div,
      abs_div, abs_of_pos hn] using hh'
  have h0 := abs_le.mp (he i)
  have h1 := abs_le.mp (he (i+1))
  simp only [Int.cast_add, Int.cast_one] at h1
  have h2 := (le_abs_self _).trans hp
  linarith only [h0.2, h1.1, h2]

end AhlbergHoffman.Strict.Roads
