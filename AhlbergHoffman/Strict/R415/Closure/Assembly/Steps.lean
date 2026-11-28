/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O065
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O066
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O067
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O068
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O069
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J7.O070
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O071
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O072
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O073
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O074
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J14.O075

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Closure.Extraction.Records1
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Evidence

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

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

omit hAtom in
/-- The already chosen initial threshold is a uniform bound, independent
of later thresholds or input roads. -/
theorem initial_uniform :
    UniformBounds (K := (orderedData hPF hp hMoment hμ).schedule.constants)
      (B := (orderedData hPF hp hMoment hμ).schedule.plan)
      (fun _ I => initialBounds hPF hp hMoment hμ I) :=
  ⟨(orderedData hPF hp hMoment hμ).schedule.threshold, fun _ _ hd hn => ⟨hd,hn⟩⟩

end AhlbergHoffman.Strict.R415.Closure
