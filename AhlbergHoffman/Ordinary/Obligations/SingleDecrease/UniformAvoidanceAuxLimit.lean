/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Uniform exact avoidance ((9.3) with `M = 0`): measure theory

Source: Part I, Sections 9 and 10 (bounded convergence).

* `measurableSet_passEvent`: the event that some start `|b| ≥ R` has nonpositive excess through `0` to a fixed
  terminal `z` is measurable (a countable union of sublevel sets of passage-time combinations);
* `tendsto_measure_zero_of_ae_eventually_notMem`: bounded convergence for events: if almost every sample
  eventually leaves the measurable events `A k`, then `P (A k) → 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.UniformAvoidanceAux

/-- The event that some start `|b| ≥ R` has nonpositive excess of passage through `0` to the terminal `z` is
measurable. -/
theorem measurableSet_passEvent (R : ℝ) (z : ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ b : ℤ × ℤ, R ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} := by
  have h : {ω : Config | ∃ b : ℤ × ℤ, R ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} =
      ⋃ b : ℤ × ℤ, ⋃ _ : R ≤ ‖toPlane b‖, {ω : Config | passExcess ω 0 b z ≤ 0} := by
    ext ω
    simp
  rw [h]
  refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => ?_
  refine measurableSet_le ?_ measurable_const
  unfold passExcess
  exact (((Shape.measurable_passageTime_real b 0).add (Shape.measurable_passageTime_real 0 z)).sub
    (Shape.measurable_passageTime_real b z))

/-- Bounded convergence for events: if almost every sample eventually leaves the measurable events `A k`, then
their probabilities tend to zero. -/
theorem tendsto_measure_zero_of_ae_eventually_notMem {P : Measure Config} [IsProbabilityMeasure P]
    {A : ℕ → Set Config} (hA : ∀ k, MeasurableSet (A k)) (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k) :
    Tendsto (fun k => P (A k)) atTop (𝓝 0) := by
  have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (A := ∅) atTop
    MeasurableSet.empty hA (by
      filter_upwards [h] with ω hω
      filter_upwards [hω] with k hk
      simp only [mem_empty_iff_false, iff_false]
      exact hk)
  simpa using h0

end AhlbergHoffman.Ordinary.UniformAvoidanceAux
