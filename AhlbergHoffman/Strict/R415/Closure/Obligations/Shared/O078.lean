/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CostPieces
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.CostBoxes

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- Transfer the proved world-road tracking events to one simultaneous event. -/
theorem ae_allRoadsTrack {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (I : Run P p S) : ∀ᵐ ω ∂I.Q F, allRoadsTrack I ω :=
  ae_all_iff.mpr fun w => ae_all_iff.mpr fun c =>
    Recipes.Integrator.ae_road_tracking hPF I w c

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- `costPieceEdges_subset`: ONE shared geometric statement, stated for each actual piece type. On the
tracking event all edges contributing to its masked interval/crossing/candidate
cost lie in the mask's box. Five cases: link, slot/tie candidates,
cut/interpolation, transition, spare. Keeping one quantified
statement shares the same tracking event and containment API for `ae_local_eq` and the
agreement of the two `carrier`s.
No cost equality or exact raw-cost locality is assumed. -/
theorem costPieceEdges_subset (I : Run P p S) (hI : Side I) (ω : I.Ω)
    (htrack : allRoadsTrack I ω) (piece : CostPiece) :
    costPieceEdges hPF hp hMoment hμ I ω piece ⊆ costPieceBox I piece := by
  exact Proofs.PilotGeometry.costPieceEdges_subset hPF hp hMoment hμ I hI ω htrack piece

end AhlbergHoffman.Strict.R415.Closure
