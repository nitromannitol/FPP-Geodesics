/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # Summing the sparse-list tail without an additive constant -/

public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

theorem tsum_geometric_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
  simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  ring

theorem sparse_tail_sum_le {a : ℝ} (ha : 0 ≤ a) (f : ℕ → ℝ) (D : ℕ)
    (hf1 : ∀ k, f k ≤ 1)
    (hf : ∀ k, f k ≤ (a / (k + 1 : ℕ)) ^ (2 * (k + 1))) :
    (∑ k ∈ range D, f k) ≤ 12 * min a (a ^ 2) := by
  have hlinear : (∑ k ∈ range D, f k) ≤ 12 * a ∧
      (∑ k ∈ range D, f k) ≤ 12 * a ^ 2 := by
    by_cases hsmall : a ≤ 1 / 2
    · have ha2 : a ^ 2 < 1 := by nlinarith only [ha, hsmall]
      have ht (k : ℕ) : f k ≤ (a ^ 2) ^ (k + 1) := by
        calc f k ≤ (a / (k + 1 : ℕ)) ^ (2 * (k + 1)) := hf k
          _ ≤ a ^ (2 * (k + 1)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact div_le_self ha (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
          _ = _ := pow_mul _ _ _
      have hs := summable_geometric_of_lt_one (sq_nonneg a) ha2
      have hsum : (∑ k ∈ range D, f k) ≤ a ^ 2 / (1 - a ^ 2) := by
        calc (∑ k ∈ range D, f k) ≤ ∑ k ∈ range D, (a ^ 2) ^ (k + 1) := sum_le_sum (fun k _ => ht k)
          _ ≤ ∑' k : ℕ, (a ^ 2) ^ (k + 1) :=
            (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)).sum_le_tsum _ (fun _ _ => by positivity)
          _ = _ := tsum_geometric_succ (sq_nonneg a) ha2
      have hsum' : (∑ k ∈ range D, f k) ≤ 2 * a ^ 2 := by
        apply hsum.trans
        apply (div_le_iff₀ (sub_pos.2 ha2)).2
        nlinarith only [sq_nonneg a, ha, hsmall, mul_nonneg (sq_nonneg a) (by nlinarith only [ha, hsmall] : 0 ≤ 1 / 2 - a ^ 2)]
      constructor
      · nlinarith only [hsum', ha, hsmall, mul_nonneg ha (by linarith only [hsmall] : 0 ≤ 1 - a)]
      · nlinarith only [hsum', sq_nonneg a]
    · have hlarge : 1 / 2 < a := lt_of_not_ge hsmall
      let B : ℕ := ⌈2 * a⌉₊
      have hB : 2 * a ≤ (B : ℝ) := Nat.le_ceil _
      have hB' : (B : ℝ) ≤ 2 * a + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * a)).le
      have ht (k : ℕ) : f k ≤ (if k < B then 1 else 0) + (1 / 2 : ℝ) ^ (k + 1) := by
        by_cases hk : k < B
        · rw [ite_eq_left hk]
          exact (hf1 k).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hk, zero_add]
          have hkr : (B : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
          have hratio : a / (k + 1 : ℕ) ≤ 1 / 2 := by
            apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).2
            push_cast
            linarith only [hB, hkr]
          calc f k ≤ (a / (k + 1 : ℕ)) ^ (2 * (k + 1)) := hf k
            _ ≤ (1 / 2 : ℝ) ^ (2 * (k + 1)) := pow_le_pow_left₀ (by positivity) hratio _
            _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hfirst : (∑ k ∈ range D, if k < B then (1 : ℝ) else 0) ≤ B := by
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        have hc := card_le_card (show (range D).filter (fun k => k < B) ⊆ range B from
          fun k hk => mem_range.2 (mem_filter.1 hk).2)
        rw [card_range] at hc
        exact_mod_cast hc
      have hgeo : (∑ k ∈ range D, (1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
        simp only [pow_succ]
        rw [← Finset.sum_mul]
        have h := mul_le_mul_of_nonneg_right (sum_geometric_two_le D) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        norm_num at h
        exact h
      have hs : (∑ k ∈ range D, f k) ≤ 6 * a := by
        have hsum := sum_le_sum (fun k (_ : k ∈ range D) => ht k)
        rw [sum_add_distrib] at hsum
        linarith only [hsum, hfirst, hgeo, hB', hlarge]
      constructor
      · linarith only [hs, ha]
      · nlinarith only [hs, mul_nonneg ha (by linarith only [hlarge] : 0 ≤ 2 * a - 1)]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)]
  exact le_min hlinear.1 hlinear.2

/-- Put the two tail-sum bounds and the deterministic length bound in the
source's common-constant minimum. -/
theorem sparse_min_comparison {x D p K : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) (hK : 1 ≤ K)
    (hxd : x ≤ D)
    (hxt : x ≤ 12 * min (K * D * Real.sqrt p) ((K * D * Real.sqrt p) ^ 2)) :
    x ≤ (12 * K ^ 2) * min D (min (D * Real.sqrt p) (D ^ 2 * p)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKsq : K ≤ K ^ 2 := by nlinarith only [mul_nonneg hK0 (sub_nonneg.2 hK)]
  have hC : 1 ≤ 12 * K ^ 2 := by nlinarith only [hK, hKsq]
  have hlin : x ≤ 12 * (K * D * Real.sqrt p) :=
    hxt.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hsqr : x ≤ 12 * (K * D * Real.sqrt p) ^ 2 :=
    hxt.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12 * K ^ 2),
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12 * K ^ 2)]
  refine le_min (hxd.trans ?_) (le_min (hlin.trans ?_) (hsqr.trans_eq ?_))
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hD
  · have h := mul_le_mul_of_nonneg_right hKsq (mul_nonneg hD (Real.sqrt_nonneg p))
    nlinarith only [h]
  · rw [mul_pow, mul_pow, Real.sq_sqrt hp]
    ring

theorem sparse_scale_min {D D' p K : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') (hp : 0 ≤ p)
    (hK : 1 ≤ K) (hcap : D' ≤ K * D) :
    min D' (min (D' * Real.sqrt p) (D' ^ 2 * p)) ≤
      K ^ 2 * min D (min (D * Real.sqrt p) (D ^ 2 * p)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKsq : K ≤ K ^ 2 := by nlinarith only [mul_nonneg hK0 (sub_nonneg.2 hK)]
  have hc : D' ≤ K ^ 2 * D := hcap.trans (mul_le_mul_of_nonneg_right hKsq hD)
  have h1 : min D' (min (D' * Real.sqrt p) (D' ^ 2 * p)) ≤ K ^ 2 * D := (min_le_left _ _).trans hc
  have h2 : min D' (min (D' * Real.sqrt p) (D' ^ 2 * p)) ≤ K ^ 2 * (D * Real.sqrt p) := by
    apply ((min_le_right _ _).trans (min_le_left _ _)).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg p)
  have h3 : min D' (min (D' * Real.sqrt p) (D' ^ 2 * p)) ≤ K ^ 2 * (D ^ 2 * p) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    have hs := (sq_le_sq₀ hD' (mul_nonneg hK0 hD)).2 hcap
    simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right hs hp
  rw [mul_min_of_nonneg _ _ (sq_nonneg K), mul_min_of_nonneg _ _ (sq_nonneg K)]
  exact le_min h1 (le_min h2 h3)

end AhlbergHoffman.Strict.R415.P4
