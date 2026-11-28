/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# One deterministic good dyadic truncation level

The choice depends on the law, before any
configuration is observed.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.R415.P4

def GoodDyadicLevel {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {k : ℕ} (U : Fin k → Ω → ℝ) (M₀ A : ℝ) (J : ℕ+) : Prop :=
  ∃ j : Fin (J : ℕ), (2 ^ j.val * M₀) *
    (∑ a, (Q {ω | 2 ^ j.val * M₀ < U a ω}).toReal) ≤ 2 * A / (J : ℝ)

/-- Pointwise geometric summation, with the full-sum bound retained in the induction. -/
theorem sum_dyadic_indicators_le {M₀ u : ℝ} (hM₀ : 0 ≤ M₀) (hu : 0 ≤ u) (J : ℕ) :
    (∑ j ∈ Finset.range J, if 2 ^ j * M₀ < u then 2 ^ j * M₀ else 0) ≤ 2 * u := by
  suffices ∀ J : ℕ,
      (∑ j ∈ Finset.range J, if 2 ^ j * M₀ < u then 2 ^ j * M₀ else 0) ≤ 2 ^ J * M₀ ∧
      (∑ j ∈ Finset.range J, if 2 ^ j * M₀ < u then 2 ^ j * M₀ else 0) ≤ 2 * u from (this J).2
  intro J
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    exact ⟨hM₀, mul_nonneg (by norm_num) hu⟩
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    by_cases h : 2 ^ J * M₀ < u
    · simp only [h, ite_true]
      constructor <;> linarith only [ih.1, h]
    · simp only [h, ite_false, add_zero]
      exact ⟨ih.1.trans (by nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) J) hM₀]), ih.2⟩

/-- The finite sum of threshold probabilities is bounded by twice the first moment. -/
theorem sum_dyadic_probability_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {U : Ω → ℝ} (hU : Measurable U) (hI : Integrable U Q) (h0 : ∀ ω, 0 ≤ U ω)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (J : ℕ) :
    (∑ j ∈ Finset.range J, (2 ^ j * M₀) * (Q {ω | 2 ^ j * M₀ < U ω}).toReal) ≤
      2 * ∫ ω, U ω ∂Q := by
  let f (j : ℕ) := {ω | 2 ^ j * M₀ < U ω}.indicator (fun _ : Ω => 2 ^ j * M₀)
  have hf j : Integrable (f j) Q := by
    apply hI.mono' ((measurable_const.indicator (measurableSet_lt measurable_const hU)).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    simp only [indicator_apply, mem_ofPred_eq]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 ^ j * M₀)]
      exact h.le
    · simpa only [norm_zero] using h0 ω
  have hsumI : Integrable (fun ω => ∑ j ∈ Finset.range J, f j ω) Q :=
    integrable_finsetSum _ (fun j _ => hf j)
  have h := integral_mono hsumI (hI.const_mul 2)
    (fun ω => by simpa only [f, indicator_apply, mem_ofPred_eq] using
      sum_dyadic_indicators_le hM₀.le (h0 ω) J)
  rw [integral_finsetSum _ (fun j _ => hf j), integral_const_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (measurableSet_lt measurable_const hU)]
  simp only [smul_eq_mul, measureReal_def, mul_comm]

/-- `GoodDyadicLevel` follows from a bound on the summed first moments. -/
theorem good_dyadic_level {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {k : ℕ} (U : Fin k → Ω → ℝ) {M₀ A : ℝ} (J : ℕ+) (hM₀ : 0 < M₀)
    (hU : ∀ a, Measurable (U a)) (hI : ∀ a, Integrable (U a) Q)
    (h0 : ∀ a ω, 0 ≤ U a ω) (hmean : (∑ a, ∫ ω, U a ω ∂Q) ≤ A) :
    GoodDyadicLevel Q U M₀ A J := by
  let b (j : ℕ) := (2 ^ j * M₀) * ∑ a, (Q {ω | 2 ^ j * M₀ < U a ω}).toReal
  have hsum : (∑ j ∈ Finset.range J, b j) ≤ 2 * A := by
    calc (∑ j ∈ Finset.range J, b j) =
        ∑ a : Fin k, ∑ j ∈ Finset.range J, (2 ^ j * M₀) * (Q {ω | 2 ^ j * M₀ < U a ω}).toReal := by
          simp only [b, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ a : Fin k, 2 * ∫ ω, U a ω ∂Q := Finset.sum_le_sum fun a _ =>
        sum_dyadic_probability_le Q (hU a) (hI a) (h0 a) hM₀ J
      _ ≤ 2 * A := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hmean (by norm_num)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast J.pos
  by_contra h
  have hbad : ∀ j ∈ Finset.range (J : ℕ), 2 * A / (J : ℝ) < b j := by
    intro j hj
    exact lt_of_not_ge (fun hle => h ⟨⟨j, Finset.mem_range.1 hj⟩, hle⟩)
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 J.ne_zero) hbad
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have havg : (J : ℝ) * (2 * A / (J : ℝ)) = 2 * A := by field_simp
  rw [havg] at hlt
  exact (not_lt_of_ge hsum) hlt

end AhlbergHoffman.Strict.R415.P4
