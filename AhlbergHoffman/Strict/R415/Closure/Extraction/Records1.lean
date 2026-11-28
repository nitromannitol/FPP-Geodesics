/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O041
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O042
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O043
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O044
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J6.O045
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O046
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O047
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O048
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O049
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O050
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O051
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O052
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O053
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O054
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O055
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O056
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O057
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O058
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O059
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O060
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O061
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O062
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O063
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O064

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Finset Extraction
variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hAtom hμ

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

end AhlbergHoffman.Strict.R415.Closure
