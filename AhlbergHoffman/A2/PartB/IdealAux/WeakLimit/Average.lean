/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite averages of probability measures

The stationary weak-limit construction averages translated marked laws over finite Følner sets.
This file packages the normalized finite sum and its evaluation on measurable sets.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The normalized finite average of a nonempty family of probability measures. -/
noncomputable def finiteAverage {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X) : ProbabilityMeasure X := by
  let ν : Measure X := (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X)
  have hcard : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hs.card_pos)
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [show ν Set.univ = (s.card : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞) by
      simp [ν, Measure.smul_apply, Measure.finsetSum_apply]]
    exact ENNReal.inv_mul_cancel hcard (by simp)
  exact ⟨ν, hν⟩

/-- Evaluation of a finite average on a measurable set. -/
theorem finiteAverage_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X)
    (A : Set X) :
    (finiteAverage s hs μ : Measure X) A =
      (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, (μ i : Measure X) A := by
  simp [finiteAverage, Measure.smul_apply, Measure.finsetSum_apply]

end AhlbergHoffman.A2.PartB.Ideal
