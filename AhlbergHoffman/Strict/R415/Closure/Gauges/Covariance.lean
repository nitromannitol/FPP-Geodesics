/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O001
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O003

public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessNetwork

/-! # J1: covariance with phases fixed before the exceptional set -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)

include hPF hp hMoment hAtom hμ

end AhlbergHoffman.Strict.R415.Closure
