/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Weighted counting of integer increments

A geometric generating function gives both sparse-list counts and arbitrarily
small exponential rates for rows with small total variation.
-/

public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

theorem int_geometric_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun z : ℤ => r ^ z.natAbs) ∧
      (∑' z : ℤ, r ^ z.natAbs) = (1 + r) / (1 - r) := by
  have hs := summable_geometric_of_lt_one hr0 hr1
  have hp : Summable (fun n : ℕ => r ^ (n + 1)) := by
    simpa only [pow_succ] using hs.mul_right r
  have h1 : Summable (fun n : ℕ => r ^ (n : ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using hs
  have hneg (n : ℕ) : (-(n + 1 : ℤ)).natAbs = n + 1 := by
    change (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have h2 : Summable (fun n : ℕ => r ^ (-(n + 1 : ℤ)).natAbs) := by simpa only [hneg] using hp
  refine ⟨Summable.of_nat_of_neg_add_one (f := fun z : ℤ => r ^ z.natAbs) h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun z : ℤ => r ^ z.natAbs) h1 h2]
  simp only [Int.natAbs_natCast, hneg, pow_succ, tsum_mul_right,
    tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  ring

/-- A finite collection of integer tuples with total absolute increment at
most `L` has this generating-function bound. No distinctness is required. -/
theorem int_vectors_card_mul_pow_le {ι : Type*} [Fintype ι] {L : ℕ} (S : Finset (ι → ℤ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcost : ∀ f ∈ S, ∑ i, (f i).natAbs ≤ L) :
    (S.card : ℝ) * r ^ L ≤ ((1 + r) / (1 - r)) ^ Fintype.card ι := by
  classical
  let A : Finset ℤ := Icc (-(L : ℤ)) L
  have hsub : S ⊆ Fintype.piFinset (fun _ : ι => A) := by
    intro f hf
    apply Fintype.mem_piFinset.2
    intro i
    have hi : (f i).natAbs ≤ L := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hcost f hf)
    have hi' : |f i| ≤ (L : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi
    exact mem_Icc.2 (abs_le.1 hi')
  have hsum : ∑ z ∈ A, r ^ z.natAbs ≤ (1 + r) / (1 - r) := by
    rw [← (int_geometric_sum hr0.le hr1).2]
    exact (int_geometric_sum hr0.le hr1).1.sum_le_tsum A (fun _ _ => pow_nonneg hr0.le _)
  calc (S.card : ℝ) * r ^ L = ∑ _ ∈ S, r ^ L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ S, ∏ i, r ^ (f i).natAbs := by
      apply sum_le_sum
      intro f hf
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hr0.le hr1.le (hcost f hf)
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : ι => A), ∏ i, r ^ (f i).natAbs :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg (fun _ _ => pow_nonneg hr0.le _))
    _ = (∑ z ∈ A, r ^ z.natAbs) ^ Fintype.card ι := by
      exact (Finset.sum_prod_piFinset A (fun _ : ι => fun z : ℤ => r ^ z.natAbs)).trans
        (by simp only [prod_const, card_univ])
    _ ≤ ((1 + r) / (1 - r)) ^ Fintype.card ι := pow_le_pow_left₀ (sum_nonneg (fun _ _ => pow_nonneg hr0.le _)) hsum _

/-- The fixed-length tuple specialization used by row counts. -/
theorem int_tuples_card_mul_pow_le {d L : ℕ} (S : Finset (Fin d → ℤ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcost : ∀ f ∈ S, ∑ i, (f i).natAbs ≤ L) :
    (S.card : ℝ) * r ^ L ≤ ((1 + r) / (1 - r)) ^ d := by
  simpa only [Fintype.card_fin] using int_vectors_card_mul_pow_le S hr0 hr1 hcost

end AhlbergHoffman.Strict.R415.P4
