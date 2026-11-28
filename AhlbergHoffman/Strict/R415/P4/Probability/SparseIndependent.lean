/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SparseMoments
import Mathlib.Tactic

/-! # Independent sparse-list estimates -/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem sparse_list_estimate_independent {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (I : GridSite → Ω → Bool)
    (hI : ∀ z, Measurable (I z)) (hind : iIndepFun I Q)
    (S : Finset (List GridSite)) {L : ℕ} (hnd : ∀ l ∈ S, l.Nodup)
    (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) :
    Integrable (fun ω => (maximumMarkedCount I S ω : ℝ)) Q ∧
      (∫ ω, (maximumMarkedCount I S ω : ℝ) ∂Q) ≤
        min ((L + 1 : ℕ) : ℝ) (12 * min
          (3 * Real.exp 1 * (L + 1 : ℕ) * Real.sqrt p)
          ((3 * Real.exp 1 * (L + 1 : ℕ) * Real.sqrt p) ^ 2)) := by
  classical
  let M := maximumMarkedCount I S
  have hm : Measurable M := measurable_maximumMarkedCount I hI S
  have hmR : Measurable (fun ω => (M ω : ℝ)) := by
    simpa only [Function.comp_def] using
      (measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp hm
  have hbound (ω : Ω) : M ω ≤ L + 1 := maximumMarkedCount_le I S hnd hcost ω
  have hint : Integrable (fun ω => (M ω : ℝ)) Q :=
    (integrable_const ((L + 1 : ℕ) : ℝ)).mono' hmR.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (hbound ω))
  refine ⟨hint, le_min ?_ ?_⟩
  · calc (∫ ω, (M ω : ℝ) ∂Q) ≤ ∫ _ : Ω, ((L + 1 : ℕ) : ℝ) ∂Q :=
        integral_mono hint (integrable_const _) (fun ω => by exact Nat.cast_le.2 (hbound ω))
      _ = _ := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · let a : ℝ := 3 * Real.exp 1 * (L + 1 : ℕ) * Real.sqrt p
    have ha : 0 ≤ a := by positivity
    let f (k : ℕ) : ℝ := if k < L + 1 then Q.real {ω | k + 1 ≤ M ω} else 0
    have hf1 (k : ℕ) : f k ≤ 1 := by
      by_cases hk : k < L + 1
      · exact (by simpa only [f, ite_eq_left hk] using (measureReal_le_one (μ := Q) (s := {ω | k + 1 ≤ M ω})))
      · simp only [f, ite_eq_right hk, zero_le_one]
    have hf (k : ℕ) : f k ≤ (a / (k + 1 : ℕ)) ^ (2 * (k + 1)) := by
      by_cases hk : k < L + 1
      · have ht := sparse_list_union_bound Q I hind S hnd hcost (Nat.succ_pos k) (by omega) hp0 hp
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
        have h0 : 0 ≤ (3 * Real.exp 1 * (L + 1 : ℕ) / (k + 1 : ℕ)) ^ (2 * (k + 1)) * p ^ (k + 1) := by positivity
        simp only [ENNReal.toReal_ofReal h0] at hr
        have heq : (3 * Real.exp 1 * (L + 1 : ℕ) / (k + 1 : ℕ)) ^ (2 * (k + 1)) * p ^ (k + 1) =
            (a / (k + 1 : ℕ)) ^ (2 * (k + 1)) := by
          let B : ℝ := 3 * Real.exp 1 * (L + 1 : ℕ) / (k + 1 : ℕ)
          calc B ^ (2 * (k + 1)) * p ^ (k + 1) = (B ^ 2 * p) ^ (k + 1) := by rw [pow_mul, mul_pow]
            _ = ((B * Real.sqrt p) ^ 2) ^ (k + 1) := by congr 1; rw [mul_pow, Real.sq_sqrt hp0]
            _ = _ := by rw [← pow_mul]; congr 1; dsimp [B, a]; ring
        rw [heq] at hr
        simpa only [f, ite_eq_left hk, Measure.real] using hr
      · simp only [f, ite_eq_right hk]
        positivity
    have hs := sparse_tail_sum_le ha f (L + 1) hf1 hf
    rw [bounded_nat_expectation Q M hm (L + 1) hbound]
    have heq : (∑ k ∈ range (L + 1), f k) = ∑ k ∈ range (L + 1), Q.real {ω | k + 1 ≤ M ω} := by
      apply sum_congr rfl
      intro k hk
      exact ite_eq_left (Finset.mem_range.1 hk)
    rw [heq] at hs
    exact hs

end AhlbergHoffman.Strict.R415.P4
