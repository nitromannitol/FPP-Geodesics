/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The elementary maximum argument behind the weak second-moment bound -/

public section

namespace AhlbergHoffman.Strict.R415.P4

theorem bernoulli_survival_bound {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m * (1 + m * p) ≤ 1 := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, mul_one, le_refl]
  | succ m ih =>
    have hp : 0 ≤ (1 - p) ^ m := pow_nonneg (sub_nonneg.2 hp1) _
    have hstep : (1 - p) * (1 + ((m + 1 : ℕ) : ℝ) * p) ≤ 1 + m * p := by
      push_cast
      nlinarith only [sq_nonneg p, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc (1 - p) ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * p)
        = (1 - p) ^ m * ((1 - p) * (1 + ((m + 1 : ℕ) : ℝ) * p)) := by rw [pow_succ, mul_assoc]
      _ ≤ (1 - p) ^ m * (1 + m * p) := mul_le_mul_of_nonneg_left hstep hp
      _ ≤ 1 := ih

theorem weak_two_from_square_maxima {p A t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 < A) (ht : 0 < t)
    (hmax : ∀ M : ℕ, 1 - (1 - p) ^ (M * M) ≤ A * (M + 1) / t) :
    p ≤ (16 * A) ^ 2 / t ^ 2 := by
  by_cases hsmall : t ≤ 16 * A
  · have hs : t ^ 2 ≤ (16 * A) ^ 2 := (sq_le_sq₀ ht.le (by positivity)).2 hsmall
    exact hp1.trans ((le_div_iff₀ (sq_pos_of_pos ht)).2 (by simpa only [one_mul] using hs))
  · have htA : 16 * A ≤ t := (lt_of_not_ge hsmall).le
    let M : ℕ := ⌊t / (8 * A)⌋₊
    have hfloor : (M : ℝ) ≤ t / (8 * A) := Nat.floor_le (by positivity)
    have hfloor' : t / (8 * A) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hx : (2 : ℝ) ≤ t / (8 * A) := (le_div_iff₀ (by positivity)).2 (by linarith only [htA])
    have hMt : t ≤ 16 * A * M := by
      have hf := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * A)).1 hfloor'
      have hx' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * A)).1 hx
      nlinarith only [hf, hx', htA]
    have hmean : A * (M + 1) / t < 1 / 2 := by
      have hf := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * A)).1 hfloor
      apply (div_lt_iff₀ ht).2
      nlinarith only [hf, htA, ht]
    have hMp : (M : ℝ) ^ 2 * p ≤ 1 := by
      by_contra h
      have hmp : 1 < (M : ℝ) ^ 2 * p := lt_of_not_ge h
      have hb : (1 - p) ^ (M * M) * (1 + (M : ℝ) ^ 2 * p) ≤ 1 := by
        simpa only [Nat.cast_mul, pow_two] using bernoulli_survival_bound hp1 (M * M)
      have hsurv : (1 - p) ^ (M * M) ≥ 1 / 2 := by
        have hm := (hmax M).trans hmean.le
        linarith only [hm]
      have hpos : 0 < 1 + (M : ℝ) ^ 2 * p := by positivity
      have hprod := mul_le_mul_of_nonneg_right hsurv hpos.le
      nlinarith only [hb, hprod, hmp]
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    have hs : t ^ 2 ≤ (16 * A * M) ^ 2 := (sq_le_sq₀ ht.le (by positivity)).2 hMt
    calc p * t ^ 2 ≤ p * (16 * A * M) ^ 2 := mul_le_mul_of_nonneg_left hs hp0
      _ = (16 * A) ^ 2 * ((M : ℝ) ^ 2 * p) := by ring
      _ ≤ (16 * A) ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMp (sq_nonneg (16 * A))

end AhlbergHoffman.Strict.R415.P4
