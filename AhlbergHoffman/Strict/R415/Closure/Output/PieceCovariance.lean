/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Covariance
public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.SlotsGood
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.PrimarySlotShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.TransitionSlotShift

/-! The split of the piece covariance statement. The primary-pieces statement remains deterministic:
selected-code covariance is proved pointwise by `PilotOutput.SelectedShift`.
Transition pieces are asserted almost surely on admitted runs: the raw
`meetPair` fallback is not covariant on meeting-failure samples. The original
statement is assembled in `PieceCovarianceAssembly`. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Almost surely the slots are good (`ae_slotsGood`). -/
theorem ae_slotsGood (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j ∧
        ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω).darts,
          (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j := by
  exact Proofs.PilotSlots.ae_slotsGood_of hPF hp hMoment hμ I hI o

/-- Covariance of the primary pieces under the slot shift (`primaryPieces_slotShift`). -/
theorem primaryPieces_slotShift {S : Schedule μ} (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hB : Closure.Improvement.RoadShift (Closure.Improvement.baselineRoad I o ω)
      (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
      (k • I.periods o) k)
    (hgood : ∀ j : ℤ, Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j ∧
      ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω).darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j)
    (hgood' : ∀ j : ℤ,
      Closure.Output.cutVertex I o j (Recipes.Output.slotShift I o k ω) ∈
          Recipes.Output.slotRegion I o j ∧
        ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j
            (Recipes.Output.slotShift I o k ω)).darts,
          (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j) :
    (∀ j : ℤ, (Closure.Output.primaryVertex I o (j + k) ω).val =
        (Closure.Output.primaryVertex I o j (Recipes.Output.slotShift I o k ω)).val +
          k • I.periods o) ∧
      ∀ j : ℤ, Recipes.Output.WalkShift
        (Closure.Output.primaryPath hPF hp hMoment hμ I o (j + k) ω)
        (Closure.Output.primaryPath hPF hp hMoment hμ I o j (Recipes.Output.slotShift I o k ω))
        (k • I.periods o) := by
  obtain ⟨m, hv, hc⟩ := hB
  exact Proofs.PilotSlots.primaryPieces_slotShift_of hPF hp hMoment hμ I o k ω m hv hc hgood hgood'

/-- Covariance of the transition pieces under the slot shift (`transitionPieces_slotShift`).
An a.e. version of the deterministic claim, excluding the null global-meeting defaults; the given
road offsets are retained. -/
theorem transitionPieces_slotShift (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (o : Fin 2) (k : ℤ)
    : ∀ᵐ ω ∂I.Q F, ∀ (mS : ℤ)
    (_hB : Closure.Improvement.RoadShift (Closure.Improvement.baselineRoad I o ω)
      (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
      (k • I.periods o) k)
    (_hS : (∀ q : ℤ, (Closure.Improvement.spareRoad I o ω).1.1 (q + mS) =
        (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q +
          k • I.periods o) ∧
      ∀ t : ℝ, (Closure.Improvement.spareRoad I o ω).1.2 (t + mS) =
        (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
    (_hT : ∀ (side : Fin 2) (j : ℤ),
      Closure.Improvement.transition hPF hp hMoment hμ I o side (j + k) ω =
        Closure.Improvement.transition hPF hp hMoment hμ I o side j
          (Recipes.Output.slotShift I o k ω)),
    (∀ j : ℤ, Closure.Output.incomingTest hPF hp hMoment hμ I o
        (Recipes.Output.slotShift I o k ω) j ↔
      Closure.Output.incomingTest hPF hp hMoment hμ I o ω (j + k)) ∧
    (∀ j : ℤ, Closure.Output.outgoingTest hPF hp hMoment hμ I o
        (Recipes.Output.slotShift I o k ω) j ↔
      Closure.Output.outgoingTest hPF hp hMoment hμ I o ω (j + k)) ∧
    (∀ (j j' : ℤ) (h : Closure.Output.incomingTest hPF hp hMoment hμ I o ω j)
      (h' : Closure.Output.incomingTest hPF hp hMoment hμ I o
        (Recipes.Output.slotShift I o k ω) j'), j = j' + k →
      ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).occurrence =
          ((Closure.Output.pieces hPF hp hMoment hμ I o
            (Recipes.Output.slotShift I o k ω)).incoming j' h').occurrence + mS ∧
        Recipes.Output.WalkShift ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).path
          ((Closure.Output.pieces hPF hp hMoment hμ I o
            (Recipes.Output.slotShift I o k ω)).incoming j' h').path (k • I.periods o)) ∧
    ∀ (j j' : ℤ) (h : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j)
      (h' : Closure.Output.outgoingTest hPF hp hMoment hμ I o
        (Recipes.Output.slotShift I o k ω) j'), j = j' + k →
      ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence =
          ((Closure.Output.pieces hPF hp hMoment hμ I o
            (Recipes.Output.slotShift I o k ω)).outgoing j' h').occurrence + mS ∧
        Recipes.Output.WalkShift
          ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).suffix
          ((Closure.Output.pieces hPF hp hMoment hμ I o
            (Recipes.Output.slotShift I o k ω)).outgoing j' h').suffix (k • I.periods o) := by
  filter_upwards [Proofs.PilotSlots.transitionPieces_slotShift_of hPF hp hMoment hμ I hI o k]
    with ω hω
  intro mS hB hS hT
  obtain ⟨m, hv, hc⟩ := hB
  exact hω mS m hv hc hS.1 hS.2 hT

end AhlbergHoffman.Strict.R415.Closure.Output
