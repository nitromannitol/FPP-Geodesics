/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Auxiliary integration facts for the stationarity lemmas. -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartA

theorem integrable_of_measurable_abs_le_one {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {f : α → ℝ}
    (hf : Measurable f) (hbound : ∀ a, |f a| ≤ 1) : Integrable f Q := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
  filter_upwards [ae_of_all Q hbound] with a ha
  simpa only [Real.norm_eq_abs, abs_of_nonneg zero_le_one] using ha

end AhlbergHoffman.A2.PartA
