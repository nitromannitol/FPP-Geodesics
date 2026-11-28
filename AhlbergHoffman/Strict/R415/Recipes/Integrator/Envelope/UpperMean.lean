/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.Windows
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.CalibrationWindows

/-! # Fixed-phase mean of the actual access envelope

Constants depend on the number
of labels and window length, not on n or microscopic occurrences.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def envelopeConstant (D : Access.AccessDesign) (Cg : ℝ) : ℝ :=
  let N : ℝ := 2*(2*D.labelRadius+1)
  D.mult*(1+2*N)*N*(5*((windowSpan D.window : ℝ)+1)+6*((windowSpan D.window : ℝ)+2)*Cg)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
