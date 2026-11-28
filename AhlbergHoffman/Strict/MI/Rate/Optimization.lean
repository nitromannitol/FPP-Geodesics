/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI

/-!
# Integer-scale optimization for the nonrandom fluctuation

This is a deterministic inequality: the integer scale is at least a prescribed threshold, and
the constant is uniform in the displacement.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem gamma0_pos {p : ℝ} (hp : 1 < p) : 0 < gamma0 p := by
  unfold gamma0
  positivity

theorem chi_pos {p : ℝ} (hp : 1 < p) : 0 < chi p := by
  unfold chi
  positivity

theorem chi_lt_one {p : ℝ} (hp : 1 < p) : chi p < 1 := by
  unfold chi
  rw [div_lt_one (by linarith only [hp])]
  linarith only [hp]

theorem chi_mul_gamma0 {p : ℝ} (hp : 1 < p) : 1 - chi p * gamma0 p = chi p := by
  unfold chi gamma0
  have h : 7 + p ≠ 0 := ne_of_gt (by linarith only [hp])
  field_simp
  ring

/-- Choose an integer scale without changing the optimized exponent. -/
theorem exists_integer_scale {p R : ℝ} (hp : 1 < p) (hR : 0 ≤ R) (r₀ : ℕ) :
    ∃ r : ℕ, r₀ ≤ r ∧ 1 ≤ r ∧
      (1 + R) * (r : ℝ) ^ (-gamma0 p) ≤ (1 + R) ^ chi p ∧
      (r : ℝ) ≤ ((r₀ : ℝ) + 2) * (1 + R) ^ chi p := by
  let S : ℝ := 1 + R
  have hS : 1 ≤ S := by dsimp [S]; linarith only [hR]
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hpow : 1 ≤ S ^ chi p := Real.one_le_rpow hS (chi_pos hp).le
  let r : ℕ := r₀ + ⌈S ^ chi p⌉₊
  have hr : S ^ chi p ≤ (r : ℝ) := by
    have h := Nat.le_ceil (S ^ chi p)
    dsimp [r]
    push_cast
    linarith only [h, (show (0 : ℝ) ≤ r₀ from Nat.cast_nonneg r₀)]
  have hr1 : 1 ≤ r := by exact_mod_cast hpow.trans hr
  refine ⟨r, Nat.le_add_right _ _, hr1, ?_, ?_⟩
  · have he : (r : ℝ) ^ (-gamma0 p) ≤ (S ^ chi p) ^ (-gamma0 p) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hpow) hr (neg_nonpos.2 (gamma0_pos hp).le)
    calc S * (r : ℝ) ^ (-gamma0 p) ≤ S * (S ^ chi p) ^ (-gamma0 p) :=
        mul_le_mul_of_nonneg_left he hS0.le
      _ = S ^ chi p := by
        rw [← Real.rpow_mul hS0.le]
        calc S * S ^ (chi p * -gamma0 p)
            = S ^ (1 : ℝ) * S ^ (chi p * -gamma0 p) := by rw [Real.rpow_one]
          _ = S ^ (1 + chi p * -gamma0 p) := (Real.rpow_add hS0 _ _).symm
          _ = S ^ chi p := by congr 1; linarith only [chi_mul_gamma0 hp]
  · have hc : (⌈S ^ chi p⌉₊ : ℝ) ≤ S ^ chi p + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hS0.le _)).le
    dsimp [r]
    push_cast
    have hmul : (r₀ : ℝ) ≤ (r₀ : ℝ) * S ^ chi p :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hpow
    nlinarith only [hc, hmul, hpow]

/-- Deterministic optimization of a family of bounds `A R r⁻ᵞ + B r`. -/
theorem bound_of_all_integer_scales {p R d A B : ℝ} (hp : 1 < p) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (r₀ : ℕ)
    (h : ∀ r : ℕ, r₀ ≤ r → 1 ≤ r →
      d ≤ A * (1 + R) * (r : ℝ) ^ (-gamma0 p) + B * r) :
    d ≤ (A + B * ((r₀ : ℝ) + 2)) * (1 + R) ^ chi p := by
  obtain ⟨r, hr₀, hr1, hdecay, hsize⟩ := exists_integer_scale hp hR r₀
  calc d ≤ A * (1 + R) * (r : ℝ) ^ (-gamma0 p) + B * r := h r hr₀ hr1
    _ ≤ A * (1 + R) ^ chi p + B * (((r₀ : ℝ) + 2) * (1 + R) ^ chi p) := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hdecay hA)
        (mul_le_mul_of_nonneg_left hsize hB)
    _ = _ := by ring

end AhlbergHoffman.Strict.Rate
