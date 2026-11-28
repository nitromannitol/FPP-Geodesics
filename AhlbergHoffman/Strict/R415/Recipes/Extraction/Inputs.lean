/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.FineChain
public import AhlbergHoffman.Strict.R415.Integrator.OwnerInputs

/-! # The per-template environment and the per-run inputs of the extraction record

The extraction record is applied per template.

* `templateEnv I a ω`: the environment of template `a`, the world of its link array
  `recipeRows a`; the geodesic of template `a` is taken in it;
* the per-run inputs from other parts for the record of every
  template of orientation `o` (access's cuts at the given exit marks, gauges, tunnels,
  cut errors and sites; the integrator's per-piece link bound), in the link frame `φ` and
  with sites in the frame `ψ`.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The environment of template `a`: the world of its link array `recipeRows a`
(S5-10). The geodesic of template `a` is taken in this environment. -/
def templateEnv (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (ω : I.Ω) : Config :=
  Gauges.environment I (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) ω

end AhlbergHoffman.Strict.R415.Recipes.Extraction
