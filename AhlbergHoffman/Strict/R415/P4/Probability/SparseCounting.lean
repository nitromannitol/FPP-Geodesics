/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Counting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The planar increment count at its optimal geometric parameter -/

public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

theorem planar_increment_card_le {m L : ℕ} (hm : 0 < m) (hmL : m ≤ L + 1)
    (S : Finset ((Fin m × Fin 2) → ℤ))
    (hcost : ∀ f ∈ S, ∑ i, (f i).natAbs ≤ L) :
    (S.card : ℝ) ≤ (3 * Real.exp 1 * (L + 1 : ℕ) / m) ^ (2 * m) := by
  have hA : (0 : ℝ) < (L + 1 : ℕ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmA : (m : ℝ) ≤ (L + 1 : ℕ) := by exact_mod_cast hmL
  let A : ℝ := (L + 1 : ℕ)
  have hA' : 0 < A := hA
  let r : ℝ := A / (A + m)
  have hr0 : 0 < r := div_pos hA (by positivity)
  have hr1 : r < 1 := by dsimp [r]; exact (div_lt_one (by positivity)).2 (by linarith only [hmr])
  have hZ : (1 + r) / (1 - r) = (2 * A + m) / m := by
    apply (div_eq_iff (sub_pos.2 hr1).ne').2
    dsimp [r]
    field_simp [hmr.ne', (add_pos hA' hmr).ne']
    ring
  have hZle : (1 + r) / (1 - r) ≤ 3 * A / m := by
    rw [hZ]
    apply (div_le_div_iff_of_pos_right hmr).2
    linarith only [hmA]
  have hinv : r⁻¹ = 1 + (m : ℝ) / A := by
    dsimp [r]
    rw [inv_div]
    field_simp [hA'.ne']
  have hpow : (r⁻¹) ^ L ≤ (Real.exp 1) ^ m := by
    rw [hinv]
    have hbase : 1 + (m : ℝ) / A ≤ Real.exp ((m : ℝ) / A) := by
      simpa only [add_comm] using Real.add_one_le_exp ((m : ℝ) / A)
    calc (1 + (m : ℝ) / A) ^ L ≤ Real.exp ((m : ℝ) / A) ^ L :=
        pow_le_pow_left₀ (by positivity) hbase L
      _ = Real.exp ((L : ℝ) * ((m : ℝ) / A)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp m := by
        apply Real.exp_le_exp.2
        have hL : (L : ℝ) ≤ A := by dsimp [A]; exact_mod_cast Nat.le_succ L
        have h := mul_le_mul_of_nonneg_right hL (div_nonneg hmr.le hA.le)
        have hc : A * ((m : ℝ) / A) = m := by field_simp [hA'.ne']
        rwa [hc] at h
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  have hc := int_vectors_card_mul_pow_le S hr0 hr1 hcost
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  rw [mul_comm m 2] at hc
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  calc (S.card : ℝ) ≤ ((1 + r) / (1 - r)) ^ (2 * m) / r ^ L :=
      (le_div_iff₀ (pow_pos hr0 _)).2 hc
    _ = ((1 + r) / (1 - r)) ^ (2 * m) * (r⁻¹) ^ L := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (3 * A / m) ^ (2 * m) * Real.exp 1 ^ m :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hZle _) hpow (by positivity) (by positivity)
    _ ≤ (3 * A / m) ^ (2 * m) * Real.exp 1 ^ (2 * m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by omega)) (by positivity)
    _ = _ := by rw [← mul_pow]; dsimp [A]; congr 1; ring

end AhlbergHoffman.Strict.R415.P4
