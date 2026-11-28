/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Percolation.Weights.Levels
public import AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb

/-!
# Helpers for the thresholds of the finite decrease

The three ingredients of the choice of levels `a_0 < l < h` with `ν [0, h] < 1/2`: every level above the
essential infimum carries positive lower mass, a lower tail of mass below `1/2` leaves positive upper mass, and
Harris's bound `1/2 ≤ p_c` turns `1/2` into the bond threshold.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.LoweringThresholdsAux

/-- The set of levels with no mass strictly below is bounded above (a probability law has bounded support
in measure). -/
theorem bddAbove_zero_lower_tails (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    BddAbove {a : ℝ≥0 | F (Iio a) = 0} := by
  have hcover : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
    ext t
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt t
  obtain ⟨n, hn⟩ : ∃ n : ℕ, F (Iio (n : ℝ≥0)) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : F (⋃ n : ℕ, Iio (n : ℝ≥0)) = 0 := measure_iUnion_null h
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
  exact ⟨n, fun a ha => le_of_not_gt fun hna => hn (measure_mono_null (Iio_subset_Iio hna.le) ha)⟩

/-- A level strictly above the essential infimum has positive lower mass. -/
theorem measure_Iic_pos_of_essInf_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F] {a : ℝ≥0}
    (ha : Strict.weightEssInf F < a) : 0 < F (Iic a) := by
  refine pos_iff_ne_zero.2 fun hz => ?_
  have hzero : F (Iio a) = 0 := measure_mono_null Iio_subset_Iic_self hz
  exact (not_le_of_gt ha) (le_csSup (bddAbove_zero_lower_tails F) hzero)

/-- A lower tail of mass below `1/2` leaves positive upper mass. -/
theorem measure_Ioi_pos_of_measure_Iic_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F] {b : ℝ≥0}
    (h : F (Iic b) < 1 / 2) : 0 < F (Ioi b) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, tsub_pos_iff_lt]
  exact h.trans (by norm_num)

/-- Harris's bound `1/2 ≤ p_c`, as an inequality in `ℝ≥0∞`. -/
theorem one_half_le_ofReal_bondCriticalProb :
    (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
  have h := ENNReal.ofReal_le_ofReal Strict.half_le_bondCriticalProb
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using h

end AhlbergHoffman.Ordinary.LoweringThresholdsAux
