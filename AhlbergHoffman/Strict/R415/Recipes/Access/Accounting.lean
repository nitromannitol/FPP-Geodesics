/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Fields
import Mathlib.Tactic

/-! # Accounting for the actual access fields

The gauge normalization `gaugeNorm D I` is positive (`gaugeNorm_pos`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem gaugeNorm_pos (D : AccessDesign) (I : Run P p S) : 0 < gaugeNorm D I :=
  Real.rpow_pos_of_pos (by exact_mod_cast I.n.pos) _

end AhlbergHoffman.Strict.R415.Recipes.Access
