/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PeriodDefect
public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum

/-! # Nonnegativity of the road infimum

The result includes the empty-class
case, for which the `EReal` infimum is positive infinity.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem roadInfimum_nonneg {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) :
    0 ≤ roadInfimum P f g n := by
  obtain ⟨B, hB⟩ := Calibration.exists_flatFace_calibration hPF p hp hMoment hμ f
  unfold roadInfimum
  apply le_sInf
  rintro β ⟨U, RA, RB, rfl⟩
  let := U.sampleMeasurable
  have hh := integral_signedPeriod_nonneg hPF hB RA 0
  apply EReal.coe_nonneg.2
  apply le_trans ?_ (le_max_left _ _)
  simpa only [signedPeriod, roadCut, Int.cast_zero, zero_add] using hh

end AhlbergHoffman.Strict.Roads
