/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.SI
import AhlbergHoffman.Strict.Percolation.Weights.Levels
import Mathlib.MeasureTheory.Measure.Interval

/-! # The separated levels of the random lowering -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.SI

theorem bddAbove_zero_lower_tails (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    BddAbove {a : ℝ≥0 | F (Iio a) = 0} := by
  have hcover : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
    ext t
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt t
  obtain ⟨n, hn⟩ : ∃ n : ℕ, F (Iio (n : ℝ≥0)) ≠ 0 := by
    by_contra h
    push Not at h
    have hz : F (⋃ n : ℕ, Iio (n : ℝ≥0)) = 0 :=
      measure_iUnion_null h
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
  refine ⟨n, fun a ha => le_of_not_gt fun hna => hn ?_⟩
  exact measure_mono_null (Iio_subset_Iio hna.le) ha

theorem low_mass_pos_of_essInf_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {a : ℝ≥0} (ha : weightEssInf F < a) : 0 < siLowMass F a := by
  have hmass : F (Iic a) ≠ 0 := by
    intro hz
    have hzero : F (Iio a) = 0 := measure_mono_null Iio_subset_Iic_self hz
    exact (not_le_of_gt ha) (le_csSup (bddAbove_zero_lower_tails F) hzero)
  exact ENNReal.toReal_pos hmass (measure_ne_top _ _)

theorem low_level_lt {F : Measure ℝ≥0} [IsProbabilityMeasure F] {bHi aLo : ℝ≥0}
    (hb : weightEssInf F < bHi) (ha : si_low_level F bHi aLo) : aLo < bHi := by
  rcases ha with ⟨_, rfl⟩ | ⟨_, _, hab⟩
  · exact hb
  · exact hab

/-- The levels of the random lowering have the properties of `si_levels`: positive low mass,
high mass above `1/2` and a positive gap `bHi - aLo`. -/
theorem si_levels_holds (F : Measure ℝ≥0) [IsProbabilityMeasure F] : si_levels F := by
  intro bHi hb hFb aLo ha
  have hL : 0 < siLowMass F aLo := by
    rcases ha with ⟨hAtom, rfl⟩ | ⟨_, ha, _⟩
    · unfold siLowMass
      rw [Percolation.measure_Iic_weightEssInf]
      exact ENNReal.toReal_pos hAtom.ne' (measure_ne_top _ _)
    · exact low_mass_pos_of_essInf_lt F ha
  have hcomp : siHighMass F bHi = 1 - (F (Iic bHi)).toReal := by
    unfold siHighMass
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one (by norm_num), ENNReal.toReal_one]
  have hsmall : (F (Iic bHi)).toReal < (1 / 2 : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top F _) (by norm_num)).2 hFb
    norm_num at h ⊢
    exact h
  refine ⟨hL, hcomp.ge, by linarith only [hsmall], ?_⟩
  exact sub_pos.mpr (by exact_mod_cast low_level_lt hb ha)

end AhlbergHoffman.Strict.SI
