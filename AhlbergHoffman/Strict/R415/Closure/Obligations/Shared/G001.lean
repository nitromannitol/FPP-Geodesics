/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.Shared.O078
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalFields

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Closing assembly of `ae_local_eq`.
`costPieceEdges_subset` supplies all cost-edge containment. The remaining proof replaces masked
costs by raw costs on that a.s. event and uses the meeting statements for local meeting agreement.
The public statement of `ae_local_eq` is unchanged. -/
theorem localFields_eq_of_costGeometry
    (hgeometry : closure_statement% @costPieceEdges_subset) (S : Schedule μ) (I : Run P p S) (hI : Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (side : Fin 2),
      Improvement.localPrimaryMinimum hPF hp hMoment hμ I o i ω = Improvement.primaryMinimum hPF hp hMoment hμ I o i ω ∧
      Improvement.localBaseline hPF hp hMoment hμ I o i ω = Improvement.baseline hPF hp hMoment hμ I o i ω ∧
      Improvement.localError hPF hp hMoment hμ I o i ω = Improvement.error hPF hp hMoment hμ I o i ω ∧
      Improvement.localTransition hPF hp hMoment hμ I o side i ω = Improvement.transition hPF hp hMoment hμ I o side i ω ∧
      Improvement.localSpare hPF hp hMoment hμ I o i ω = Improvement.spare hPF hp hMoment hμ I o i ω ∧
      Improvement.localCutGauge hPF hp hMoment hμ I o i ω = Improvement.cutGauge hPF hp hMoment hμ I o i ω ∧
      (∀ a, Improvement.localX hPF hp hMoment hμ I a i ω = Improvement.phasedX hPF hp hMoment hμ I a i ω) ∧
      ∀ (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ),
        Improvement.localRecipeRows hPF hp hMoment hμ I a j k ω = Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k ω := by
  filter_upwards [ae_allRoadsTrack hPF I, Improvement.ae_cutHit hPF S I hI o,
    Improvement.ae_transitionHit hPF S I hI o] with ω htrack hcut htrans
  intro i side
  exact Proofs.PilotGeometry.localFields_eq hPF hp hMoment hμ I hI o ω htrack
    (fun piece => hgeometry hPF hp hMoment hμ I hI ω htrack piece) hcut
    (fun side i => (htrans side i).1) (fun side i => (htrans side i).2) i side

end AhlbergHoffman.Strict.R415.Closure
