/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O007
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O008
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O009
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O010
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O012
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O013
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O014
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O015

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Closure.Gauges.Covariance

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
