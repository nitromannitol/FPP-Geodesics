/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment

/-!
# Proof of `AhlbergHoffman.Strict.assumptionA1_of_noAtoms_moment`

An atomless law with a finite `p`-th moment, `p > 1`, satisfies A1, by the quantitative estimate
of the second moment of the minimum of four weights in `AhlbergHoffman.Strict.Providers.StageA`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.Interfaces.AssumptionA1OfNoAtomsMoment

/-- A finite `p`-moment for `p > 1` and atomlessness give the existing A1 assumption. -/
theorem assumptionA1_of_noAtoms_moment
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) : AssumptionA1 P :=
  AhlbergHoffman.Strict.Providers.StageA.assumptionA1_of_noAtoms_moment
    P F hNoAtoms hPF p hp hMoment

end AhlbergHoffman.Strict.Providers.Interfaces.AssumptionA1OfNoAtomsMoment
