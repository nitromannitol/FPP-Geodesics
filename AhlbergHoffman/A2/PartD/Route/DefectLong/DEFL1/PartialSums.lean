/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sublinear increments of partial sums with a Cesàro limit
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- Nonnegative terms with Cesàro limit `A` have partial-sum increments `o(j)` over windows of length
`o(j)` at distance `j`. -/
theorem partialSums_window_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {A : ℝ}
    (h : Tendsto (fun m : ℕ => (∑ i ∈ range m, a i) / m) atTop (nhds A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ j k : ℕ, |(k : ℝ) - j| ≤ δ * j →
      ∑ i ∈ Ico (min j k) (max j k), a i ≤ ε * j + C := by
  set S : ℕ → ℝ := fun m => ∑ i ∈ range m, a i with hS
  have hSmono : Monotone S := fun m n hmn => by
    simpa [hS] using Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun i _ _ => ha i)
  have hη : 0 < ε / 6 := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.eventually (Metric.ball_mem_nhds A hη))
  set M' : ℕ := M + 1 with hM'
  have hMge : ∀ m : ℕ, M' ≤ m → |S m - m * A| ≤ ε / 6 * m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have := hM m (by omega)
    rw [Real.dist_eq] at this
    have h2 : |S m / m - A| * m < ε / 6 * m := by exact mul_lt_mul_of_pos_right this hm0
    have h3 : |S m / m - A| * m = |S m - m * A| := by
      rw [← abs_of_pos hm0, ← abs_mul, abs_of_pos hm0]
      congr 1
      field_simp
    rw [← h3]
    exact h2.le
  refine ⟨min (1 / 2) (ε / (2 * (|A| + 1))), by positivity, S (3 * M'), fun j k hjk => ?_⟩
  set δ := min (1 / 2 : ℝ) (ε / (2 * (|A| + 1))) with hδ
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (|A| + 1)) := min_le_right _ _
  have hδ0 : 0 ≤ δ := by positivity
  have hsum : ∑ i ∈ Ico (min j k) (max j k), a i = S (max j k) - S (min j k) := by
    rw [Finset.sum_Ico_eq_sub _ (min_le_max)]
  have hjk' := abs_le.1 hjk
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hmax : ((max j k : ℕ) : ℝ) ≤ (1 + δ) * j := by
    rcases le_total j k with h1 | h1
    · rw [max_eq_right h1]; linarith only [hjk'.2]
    · rw [max_eq_left h1]; linarith only [hjk'.1, hjk'.2]
  by_cases hj : j < 2 * M'
  · have hk : k < 3 * M' := by
      have : (k : ℝ) < 3 * M' := by
        have : (j : ℝ) < 2 * M' := by exact_mod_cast hj
        linarith only [hjk'.2, this, mul_nonneg hj0 (sub_nonneg.2 hδ1)]
      exact_mod_cast this
    rw [hsum]
    have h1 : S (max j k) ≤ S (3 * M') := hSmono (by omega)
    have h2 : 0 ≤ S (min j k) := Finset.sum_nonneg fun i _ => ha i
    have h3 : 0 ≤ ε * j := by positivity
    linarith
  · have hj2 : 2 * M' ≤ j := not_lt.1 hj
    have hmin : M' ≤ min j k := by
      have : (j : ℝ) / 2 ≤ k := by
        linarith only [hjk'.1, mul_nonneg hj0 (sub_nonneg.2 hδ1)]
      have h4 : M' ≤ k := by
        have : (2 * M' : ℝ) ≤ j := by exact_mod_cast hj2
        have h5 : (M' : ℝ) ≤ k := by linarith
        exact_mod_cast h5
      exact le_min (by omega) h4
    have hM1 : M' ≤ max j k := hmin.trans (min_le_max)
    have e1 := abs_le.1 (hMge _ hM1)
    have e2 := abs_le.1 (hMge _ hmin)
    rw [hsum]
    have hdiff : ((max j k : ℕ) : ℝ) - (min j k : ℕ) = |(k : ℝ) - j| := by
      rcases le_total j k with h1 | h1
      · rw [max_eq_right h1, min_eq_left h1, abs_of_nonneg (by simpa using h1)]
      · rw [max_eq_left h1, min_eq_right h1, abs_of_nonpos (by simpa using h1)]; ring
    have hmin' : ((min j k : ℕ) : ℝ) ≤ j := by exact_mod_cast min_le_left j k
    have hA : |A| * (δ * j) ≤ ε / 2 * j := by
      have h6 : δ * (|A| + 1) ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|A| + 1))).1 hδ2
        linarith
      have h7 : |A| * δ ≤ ε / 2 := by linarith only [h6, hδ0]
      have := mul_le_mul_of_nonneg_right h7 hj0
      linarith only [this]
    have hd0 : 0 ≤ ((max j k : ℕ) : ℝ) - (min j k : ℕ) := by rw [hdiff]; exact abs_nonneg _
    have hd1 : (((max j k : ℕ) : ℝ) - (min j k : ℕ)) * A ≤ |A| * (δ * j) := by
      calc _ ≤ (((max j k : ℕ) : ℝ) - (min j k : ℕ)) * |A| :=
            mul_le_mul_of_nonneg_left (le_abs_self A) hd0
        _ = |A| * |(k : ℝ) - j| := by rw [hdiff]; ring
        _ ≤ |A| * (δ * j) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
            exact hjk
    have h8 : 0 ≤ S (3 * M') := Finset.sum_nonneg fun i _ => ha i
    have hmax' : ((max j k : ℕ) : ℝ) ≤ 3 / 2 * j := by
      have := mul_le_mul_of_nonneg_right hδ1 hj0
      linarith only [hmax, this]
    have p1 := mul_le_mul_of_nonneg_left hmax' hε.le
    have p2 := mul_le_mul_of_nonneg_left hmin' hε.le
    linarith only [e1.2, e2.1, hd1, hA, h8, p1, p2, mul_nonneg hε.le hj0]

end AhlbergHoffman.A2.PartD
