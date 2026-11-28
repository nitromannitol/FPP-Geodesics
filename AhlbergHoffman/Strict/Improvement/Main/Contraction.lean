/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Obligations.NoFlatFace
public import AhlbergHoffman.Strict.Statements.ContractionProperty

/-!
# Provider of `contraction_property` (vacuous)

`ContractionProperty P μ` begins with `∀ f : FlatFace μ`; the lemma `noFlatFace` refutes every flat face, so this
is a vacuous derivation after the main route, never fed back into it. Statement
exactly the frozen `contraction_property`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Improvement.Main

/-- The frozen contraction property holds vacuously. -/
theorem contraction_property
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ContractionProperty P μ := fun f =>
  (noFlatFace P F hPF p hp hMoment hAtom μ hμ f).elim

end AhlbergHoffman.Strict.Improvement.Main
