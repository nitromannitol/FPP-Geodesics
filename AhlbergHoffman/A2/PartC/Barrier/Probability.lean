/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Probability limits from eventual exclusion and small exceptional events

The almost-sure eventual index is allowed to depend on the configuration. The small covering
event is fixed before taking the sequence limit.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.Barrier

theorem tendsto_measure_zero_of_ae_eventually_not_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (havoid : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) :
    Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [havoid] with ω hω
    filter_upwards [hω] with n hn
    simp only [hn, mem_empty_iff_false]
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hA hev

/-- If for every positive error tolerance there is a fixed measurable event of at most that
probability which almost surely eventually covers `A n`, then `P (A n)` tends to zero. -/
theorem tendsto_measure_zero_of_small_eventual_cover {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : Set Ω, MeasurableSet B ∧ P B ≤ ε ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n → ω ∈ B) :
    Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨B, hB, hPB, hcover⟩ := hsmall (ε / 2) hhalf
  have havoid : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n \ B := by
    filter_upwards [hcover] with ω hω
    filter_upwards [hω] with n hn hmem
    exact hmem.2 (hn hmem.1)
  have hdiff := tendsto_measure_zero_of_ae_eventually_not_mem P (fun n => A n \ B)
    (fun n => (hA n).diff hB) havoid
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hdiff (ε / 2) hhalf] with n hn
  calc
    P (A n) ≤ P (B ∪ (A n \ B)) := measure_mono (by
      intro ω hω
      by_cases hωB : ω ∈ B
      · exact Or.inl hωB
      · exact Or.inr ⟨hω, hωB⟩)
    _ ≤ P B + P (A n \ B) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hPB hn
    _ = ε := ENNReal.add_halves ε

end AhlbergHoffman.A2.PartC.Barrier
