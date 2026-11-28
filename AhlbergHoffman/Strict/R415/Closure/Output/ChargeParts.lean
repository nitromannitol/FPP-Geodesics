/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.PieceIdentities
public import AhlbergHoffman.Strict.R415.Closure.Output.PiecesOffset
public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.SparePeriod
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.LocalChargeParts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ArrivalCost
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.DepartureCost

/-! # A split of `ae_localCharge`

`ae_localCharge` equates the `carrier`'s charge with the charge recipe. Both are `outputCharge`
(Charges.lean), with different predicates and costs. The `carrier` uses its tests
`|C^±| ≤ K ∧ route exists`, the primary costs and the actual replacement costs. The recipe
(`slotCharge`) uses `|C^±| ≤ K`, `Z` and `C^-_{a−B} + Σ spare_k + C^+_{b+B}`. `ae_routes` makes the
tests equal and `ae_primaryCost` makes the primary costs `Z`.
`replacementWalk_correctedCost` (Walks.lean) splits the actual replacement cost exactly into
`arrivalCost + (spare window) + departureCost`, for any spare gauge. With the interpolated spare
gauge of the marked spare gauges `H_s`, the window is the sum of the corrected spare periods
(`P2.interpolatedGauge_cut` and telescoping). What remains is three a.s. identities in original
units:

* `ae_arrivalCost`: the actual incoming route costs `β C_k^-`. Its raw cost telescopes against
  `incomingRaw`: 62 links (the selected code's cost is `transitionLink`), the 61 center
  movements of `chainInterior`, `chainEnds`, and the baseline and spare raw costs. Every route edge
  must be retained in the transition world (band `[−3s, 13s]`); `cutPair = totalCut` comes from
  the meeting statement for the canonical cuts.
* `ae_departureCost`: the mirror for the outgoing route and `outgoingRaw`.
* `ae_sparePeriod`: the spare corrected periods in the original weights are `β spare_k`; the
  spare tube is retained in the spare completion (the tube argument for the inserted baselines).

`localCharge_eq_of_parts` is the deterministic bookkeeping above: `outputCharge` congruence
(predicates by `propext`, primary costs, costs on accepted clusters only) and the replacement
split. `ae_localCharge` is proved below from these parts, `ae_primaryCost` and `ae_routes`
(`ae_localCharge_of_parts`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output.ChargeParts

open Integrator Recipes Recipes.Output Deterministic.Replacement Closure.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Deterministic bookkeeping** (`localCharge_eq_of_parts`). At one world point: if the primary
pieces cost `Z` (the conclusion of `ae_primaryCost`), every route exists (that of `ae_routes`), and
every arrival, departure and spare
period costs its recipe value times `β` (with the interpolated marked spare gauges `H_s`), then the
`carrier`'s charge is the charge recipe. Proof: the tests are the charge tests (`propext`), the
primary costs are `Z`, and on every accepted cluster `replacementWalk_correctedCost`,
`P2.interpolatedGauge_cut` and the telescoping of `P2.correctedPeriod` give
`β (C^-_{a−B} + Σ_{k ∈ [a−B+64, b+B+1−64)} spare_k + C^+_{b+B})`; `rootReplacementCost` reads the
costs only on accepted clusters. -/
theorem localCharge_eq_of_parts (S : Schedule μ) (I : Run P p S) (R : ℕ) (hR : 64 ≤ R)
    (M : ℝ) (o : Fin 2) (ω : I.Ω)
    (hZ : ∀ j, (pieces hPF hp hMoment hμ I o ω).primaryCost I.f.h (World.weights ω)
        (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
      alignedZ hPF hp hMoment hμ I o j ω)
    (hroutes : ∀ k, (incomingArrival hPF hp hMoment hμ I o k ω).isSome ∧
      (outgoingDeparture hPF hp hMoment hμ I o k ω).isSome)
    (hA : ∀ k (hk : incomingTest hPF hp hMoment hμ I o ω k),
      arrivalCost ((pieces hPF hp hMoment hμ I o ω).incoming k hk) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o k ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 0 k ω)
    (hD : ∀ j (hj : outgoingTest hPF hp hMoment hμ I o ω j),
      departureCost ((pieces hPF hp hMoment hμ I o ω).outgoing j hj) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + 1) ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 1 j ω)
    (hV : ∀ k, P2.correctedPeriod I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
        (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω) k =
      I.β * Closure.Improvement.spare hPF hp hMoment hμ I o k ω) :
    ∀ j, (carrier hPF hp hMoment hμ R hR I M o ω).localCharge I.f.h (World.weights ω)
        (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
      alignedCharge hPF hp hMoment hμ R I M o j ω := by
  intro j
  exact Proofs.PilotAccess.localCharge_eq_slotCharge (pieces hPF hp hMoment hμ I o ω) R hR I.f.h
    (World.weights ω) (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω)
    (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω) I.β
    (Proofs.PilotAccess.beta_pos I).ne' (fun i => alignedZ hPF hp hMoment hμ I o i ω)
    (fun k => Closure.Improvement.transition hPF hp hMoment hμ I o 0 k ω)
    (fun k => Closure.Improvement.transition hPF hp hMoment hμ I o 1 k ω)
    (fun k => Closure.Improvement.spare hPF hp hMoment hμ I o k ω) I.plan.Kδ M
    (fun k => ⟨And.left, fun hk => ⟨hk, (hroutes k).1⟩⟩)
    (fun k => ⟨And.left, fun hk => ⟨hk, (hroutes k).2⟩⟩) hZ hA hD hV j

/-- **Incoming arrivals** (`ae_arrivalCost`). Almost surely every successful incoming
transition, corrected by `g_k` at its cut and by the interpolated marked spare gauges, costs
`β C_k^-` in original units: the route's raw cost telescopes against `incomingRaw` (links,
center movements, seams, baseline and spare portions), and the route's edges are retained in the
transition world. -/
theorem ae_arrivalCost_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks)
    (h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (h2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k (hk : incomingTest hPF hp hMoment hμ I o ω k),
      arrivalCost ((pieces hPF hp hMoment hμ I o ω).incoming k hk) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o k ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 0 k ω := by
  refine Proofs.PilotAccess.ae_arrivalCost_eq hPF hp hMoment hμ I hI o (h0 hPF hp hMoment hμ S I hI)
    (h1 hPF S I hI o) ?_
  filter_upwards [h2 hPF S I hI o] with ω hT k
  exact ⟨(hT 0 k).1, (hT 0 k).2⟩

/-- Proof of `ae_arrivalCost`. -/
theorem ae_arrivalCost (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k (hk : incomingTest hPF hp hMoment hμ I o ω k),
      arrivalCost ((pieces hPF hp hMoment hμ I o ω).incoming k hk) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o k ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 0 k ω := by
  exact ae_arrivalCost_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit S I hI o

/-- **Outgoing departures** (`ae_departureCost`). The mirror of `ae_arrivalCost`: almost surely every
successful outgoing transition costs `β C_j^+` (`outgoingRaw`, spare gauge at the marked cut
`j − 63`, `g_{j+1}` at the end). -/
theorem ae_departureCost_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks)
    (h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (h2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j (hj : outgoingTest hPF hp hMoment hμ I o ω j),
      departureCost ((pieces hPF hp hMoment hμ I o ω).outgoing j hj) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + 1) ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 1 j ω := by
  refine Proofs.PilotAccess.ae_departureCost_eq hPF hp hMoment hμ I hI o
    (h0 hPF hp hMoment hμ S I hI) (h1 hPF S I hI o) ?_
  filter_upwards [h2 hPF S I hI o] with ω hT j
  exact ⟨(hT 1 j).1, (hT 1 j).2⟩

/-- Proof of `ae_departureCost`. -/
theorem ae_departureCost (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j (hj : outgoingTest hPF hp hMoment hμ I o ω j),
      departureCost ((pieces hPF hp hMoment hμ I o ω).outgoing j hj) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (Closure.Improvement.spareRoad I o ω)
            (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + 1) ω) =
        I.β * Closure.Improvement.transition hPF hp hMoment hμ I o 1 j ω := by
  exact ae_departureCost_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit S I hI o

/-- **Spare periods** (`ae_sparePeriod`). Almost surely every corrected spare period in the
original weights is `β` times the spare field: the spare road's tracking tube is retained in its
own completion (the argument for the inserted baselines), so the two environments agree on the
period's edges. -/
theorem ae_sparePeriod_obligation
    (_h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, P2.correctedPeriod I.f.h (World.weights ω)
        (Closure.Improvement.spareRoad I o ω)
        (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω) k =
      I.β * Closure.Improvement.spare hPF hp hMoment hμ I o k ω := by
  exact Proofs.PilotAccess.ae_sparePeriod_eq hPF hp hMoment hμ I hI o

/-- Proof of `ae_sparePeriod`. -/
theorem ae_sparePeriod (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, P2.correctedPeriod I.f.h (World.weights ω)
        (Closure.Improvement.spareRoad I o ω)
        (fun m => Closure.Improvement.spareGauge hPF hp hMoment hμ I o m ω) k =
      I.β * Closure.Improvement.spare hPF hp hMoment hμ I o k ω := by
  exact ae_sparePeriod_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Improvement.road_reuse S I hI o

/-- **`ae_localCharge` from its parts** (with `ae_primaryCost` and `ae_routes`): the statement of
`Closure.Output.ae_localCharge`. -/
theorem ae_localCharge_of_parts (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      (carrier hPF hp hMoment hμ R hR I M o ω).localCharge I.f.h (World.weights ω)
          (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
        alignedCharge hPF hp hMoment hμ R I M o j ω := by
  filter_upwards [ae_primaryCost hPF hp hMoment hμ S I hI o, ae_routes hPF hp hMoment hμ S I hI o,
    ae_arrivalCost hPF hp hMoment hμ S I hI o, ae_departureCost hPF hp hMoment hμ S I hI o,
    ae_sparePeriod hPF hp hMoment hμ S I hI o] with ω hZ hr hA hD hV
  exact localCharge_eq_of_parts hPF hp hMoment hμ S I R hR M o ω hZ hr hA hD hV

end AhlbergHoffman.Strict.R415.Closure.Output.ChargeParts
