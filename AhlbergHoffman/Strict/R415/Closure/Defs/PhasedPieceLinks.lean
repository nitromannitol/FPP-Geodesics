/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.PhasedGauge
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkBounds
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Pieces

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Effective endpoint gauge using the link's own phased center gauge. -/
def phasedEffectiveGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (ω : I.Ω) (u : ℝ) : ℝ :=
  phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) +
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
      (Links.center I w j row ω) u

end AhlbergHoffman.Strict.R415.Closure
