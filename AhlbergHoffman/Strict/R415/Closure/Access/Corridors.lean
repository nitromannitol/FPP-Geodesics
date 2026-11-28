/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O022
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O023
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O024
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O025
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O026
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O027
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O028
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O029
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O030
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O031
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O032
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O033

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hAtom hμ





end AhlbergHoffman.Strict.R415.Closure
