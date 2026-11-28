/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.PeierlsCountAux
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The tail bound for usable edges

Summing `measure_peierlsBad_le` over `j ≥ n₀`: with `q = ν([0, b₀)) < 1/64` and `ϑ = 8 √q`,
`P(usableFrom b₀ n₀ x)ᶜ ≤ ϑ^{n₀}/(1 - ϑ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part1

theorem compl_usableFrom_eq (b₀ : ℝ≥0) (n₀ : ℕ) (x : ℤ × ℤ) :
    (usableFrom b₀ n₀ x)ᶜ = ⋃ i : ℕ, peierlsBad b₀ x (n₀ + i) := by
  ext ω
  simp only [usableFrom, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion, peierlsBad]
  constructor
  · rintro ⟨y, p, hp, hl, h⟩
    exact ⟨p.length - n₀, y, p, hp, by omega, by omega⟩
  · rintro ⟨i, y, p, hp, hl, h⟩
    exact ⟨y, p, hp, by omega, by omega⟩

theorem real_bound (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : ℕ) :
    (8 : ℝ) ^ j * (s ^ 2) ^ ((j + 1) / 2) ≤ (8 * s) ^ j := by
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 (by omega)) (by positivity)

/-- **The tail bound for usable edges** for an i.i.d. law: `ϑ < 1`, the event is Borel, and the Peierls
bound holds. -/
theorem usableFrom_compl_tail {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (b₀ : ℝ≥0) (hq : F (Iio b₀) < 1 / 64)
    (x : ℤ × ℤ) (n₀ : ℕ) :
    8 * Real.sqrt (F (Iio b₀)).toReal < 1 ∧ MeasurableSet (usableFrom b₀ n₀ x) ∧
      (P (usableFrom b₀ n₀ x)ᶜ).toReal ≤
        (8 * Real.sqrt (F (Iio b₀)).toReal) ^ n₀ / (1 - 8 * Real.sqrt (F (Iio b₀)).toReal) := by
  set r : ℝ := (F (Iio b₀)).toReal with hr
  set s : ℝ := Real.sqrt r with hs
  have hfin : F (Iio b₀) ≠ ∞ := measure_ne_top _ _
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr64 : r < 1 / 64 := by
    have := (ENNReal.toReal_lt_toReal hfin (by simp)).2 hq
    simpa using this
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs8 : s < 1 / 8 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have hϑ : 8 * s < 1 := by linarith
  refine ⟨hϑ, ?_, ?_⟩
  · rw [← MeasurableSet.compl_iff, compl_usableFrom_eq]
    exact MeasurableSet.iUnion fun i => measurableSet_peierlsBad b₀ x (n₀ + i)
  · have hgeo : Summable fun i : ℕ => (8 * s) ^ (n₀ + i) := by
      simp only [pow_add]
      exact (summable_geometric_of_lt_one (by positivity) hϑ).mul_left _
    have hsum : ∑' i : ℕ, (8 * s) ^ (n₀ + i) = (8 * s) ^ n₀ / (1 - 8 * s) := by
      simp only [pow_add]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hϑ]
      field_simp
    have hle : P (usableFrom b₀ n₀ x)ᶜ ≤ ENNReal.ofReal ((8 * s) ^ n₀ / (1 - 8 * s)) := by
      rw [compl_usableFrom_eq, ← hsum, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hgeo]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
      refine (measure_peierlsBad_le hP b₀ x (n₀ + i)).trans ?_
      have hq' : F (Iio b₀) = ENNReal.ofReal (s ^ 2) := by
        rw [hs2, hr, ENNReal.ofReal_toReal hfin]
      rw [hq', ← ENNReal.ofReal_pow (by positivity),
        show (8 : ℝ≥0∞) ^ (n₀ + i) = ENNReal.ofReal ((8 : ℝ) ^ (n₀ + i)) by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (real_bound s hs0 (by linarith) _)
    exact ENNReal.toReal_le_of_le_ofReal (by
      have : 0 < 1 - 8 * s := by linarith
      positivity) hle

end AhlbergHoffman.Bigeo.Part1
