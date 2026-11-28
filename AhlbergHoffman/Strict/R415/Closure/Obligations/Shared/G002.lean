/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.Shared.O078
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.CarrierEq

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Closing assembly of the almost sure agreement of the localized `carrier` with the aligned one.
Use `costPieceEdges_subset` for every candidate and eligible-code cost, then `ae_local_eq` to
identify all fields. The relative first-minimum rule, tie rule, tests, routes and `carrier`
then agree a.s., simultaneously for all caps. -/
theorem localCarrier_eq_of_costGeometry
    (hgeometry : closure_statement% @costPieceEdges_subset)
    (hfields : closure_statement% @Improvement.ae_local_eq) (S : Schedule μ) (I : Run P p S) (hI : Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) :
    ∀ᵐ ω ∂I.Q F, ∀ (M : ℝ) (o : Fin 2),
      Output.localCarrier hPF hp hMoment hμ R hR I M o ω = Output.carrier hPF hp hMoment hμ R hR I M o ω := by
  filter_upwards [ae_allRoadsTrack hPF I,
    ae_all_iff.mpr fun o => hfields hPF hp hMoment hμ S I hI o,
    ae_all_iff.mpr fun o => Improvement.ae_transitionHit hPF S I hI o] with ω htrack hloc htrans
  intro M o
  exact Proofs.PilotGeometry.localCarrier_eq hPF hp hMoment hμ R hR I ω
    (fun piece => hgeometry hPF hp hMoment hμ I hI ω htrack piece)
    (fun o i => (hloc o i 0).1) (fun o side i => (hloc o i side).2.2.2.1)
    (fun o side i => (htrans o side i).1) (fun o side i => (htrans o side i).2) M o

end AhlbergHoffman.Strict.R415.Closure
