/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.SelectedLinks
public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CutGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CarrierShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.PrimaryCost
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRoutes

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The primary piece costs `Z`** (`ae_primaryCost`). Almost surely, for every
slot, the `carrier`'s primary piece, corrected by the cut gauges `g_i, g_{i+1}` in the ORIGINAL
environment and normalized, is `Z_i = min(B_i, X_i/β + E_i)`: the cut vertices lie in their slot
regions, the selected link is attached forward at both walls (`totalPrimaryCrossing` takes
its attached branch), its cost is the infimum, the cheaper candidate is kept with ties on the
baseline, all edges lie in `|z| ≤ s`, so primary-world costs are original costs.
Uses the identification of baselines with label roads, the meeting statement for the cuts,
measurability and the selected-link statement. -/
theorem ae_primaryCost (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      (pieces hPF hp hMoment hμ I o ω).primaryCost I.f.h (World.weights ω)
          (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
        alignedZ hPF hp hMoment hμ I o j ω := by
  exact Proofs.PilotPrimary.primaryCost_ae hPF hp hMoment hμ (ae_vertexLinks hPF hp hMoment hμ) I hI o

/-- **Every transition route exists** (`ae_routes`). Almost surely, for every slot, the incoming
arrival and the outgoing departure exist: every chain link is selected, every wall arm between
consecutive links and at the two ends is forward (row increments `s(1 ± 10/T*)`, end clearance
`17s/64 > s/4`), the baseline pieces are forward (disjoint ordered intersection intervals), and the
spare meetings precede (follow) the marked spare cuts.
Uses the meeting statements for the cuts and the transitions, the nonempty crossing classes and
the selected-link statement. -/
theorem ae_routes (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k,
      (incomingArrival hPF hp hMoment hμ I o k ω).isSome ∧
        (outgoingDeparture hPF hp hMoment hμ I o k ω).isSome := by
  exact Proofs.PilotPrimary.routes_ae hPF hp hMoment hμ (ae_vertexLinks hPF hp hMoment hμ) I hI o

end AhlbergHoffman.Strict.R415.Closure.Output
