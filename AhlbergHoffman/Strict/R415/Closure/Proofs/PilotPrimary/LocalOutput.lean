/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalPieces
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.OutputMeasurable
public import AhlbergHoffman.Strict.R415.Recipes.Output.ClockMeasurability
import Mathlib.Tactic

/-! # Measurability of the localized output

The localized flags `M < Z_j` are measurable (the localized slot minimum, `LocalMeasurable`), and
`PiecesMeasurable` of the localized pieces is assembled from the lemmas of `LocalPieces`,
`LocalTests` and `LocalFibers` (this file does not import `Roads.lean`, whose
`piecesMeasurable_local` is the same assembly). The output is then measurable by the argument for
`Recipes.Output.outputOnWorld` (`ClockMeasurability.lean`), with the localized chain,
partition and output record: this is the proof for the aligned output record
(`Closure/Proofs/PilotOutput/OutputMeasurable.lean`) with the localized objects.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_localZ (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (Closure.Output.localZ hPF hp hMoment hμ I o j) :=
  (measurable_localBaseline hPF hp hMoment hμ I o j).min
    (((measurable_localX hPF hp hMoment hμ I (Links.primaryLink I o) j).div_const _).add
      (measurable_localError hPF hp hMoment hμ I o j))

theorem measurable_localFlags (I : Run P p S) (M : ℝ) (o : Fin 2) (j : ℤ) :
    Measurable fun ω =>
      Recipes.Output.carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω j :=
  measurableSet_setOfPred.mp
    (measurableSet_lt measurable_const (measurable_localZ hPF hp hMoment hμ I o j))

/-- `PiecesMeasurable` of the localized pieces, from the lemmas on the localized tests, primary pieces and routes. -/
theorem localPiecesMeasurable (I : Run P p S) (o : Fin 2) :
    Recipes.Output.PiecesMeasurable
      (fun ω => Closure.Output.localPieces hPF hp hMoment hμ I o ω) where
  Um_meas j := (localTests_measurable hPF hp hMoment hμ I o j).1
  Up_meas j := (localTests_measurable hPF hp hMoment hμ I o j).2
  vertex j := (localPrimaryPieces_measurable hPF hp hMoment hμ I o j).1
  primary_length j := (localPrimaryPieces_measurable hPF hp hMoment hμ I o j).2.1
  primary_vertex j m := (localPrimaryPieces_measurable hPF hp hMoment hμ I o j).2.2 m
  spare _ := Recipes.Primary.measurable_vertex (measurable_spareRoad I o) measurable_const
  incoming_occurrence j := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).1
  incoming_length j := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).2.1
  incoming_vertex j m := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).2.2.1 m
  outgoing_occurrence j := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).2.2.2.1
  outgoing_length j := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).2.2.2.2.1
  outgoing_vertex j m := (localTransitionPieces_measurable hPF hp hMoment hμ I o j).2.2.2.2.2 m

/-! ### Measurability of the localized output record -/

section Carrier

variable (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2)
  (hS : Recipes.Output.PiecesMeasurable
    fun ω => Closure.Output.localPieces hPF hp hMoment hμ I o ω)
  (hF : ∀ j, Measurable fun ω =>
    Recipes.Output.carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω j)
include hS hF

theorem measurable_localChain_vertex (q : ℤ) :
    Measurable fun ω => (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω).vertex q :=
  Recipes.Output.measurable_chain_vertex hS hF (Recipes.Output.clusterGap_ge R)
    Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
    (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R)
    (fun ω => Closure.Output.primaryVertex_injective I o ω) q

theorem measurable_localChain_blockStart (k : ℤ) :
    Measurable fun ω =>
      Roads.blockStart (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω).lengths k :=
  Recipes.Output.measurable_chain_blockStart hS hF (Recipes.Output.clusterGap_ge R)
    Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
    (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R)
    (fun ω => Closure.Output.primaryVertex_injective I o ω) k

theorem measurable_localBoundary (k : ℤ) :
    Measurable fun ω => (Closure.Output.localPartition hPF hp hMoment hμ R I M o ω).boundary k :=
  Recipes.Output.measurable_partition_boundary hF hS.Um_meas hS.Up_meas
    (Recipes.Output.clusterGap_ge R) (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R) k

theorem measurable_localClock (u : ℝ) :
    Measurable fun ω =>
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock u :=
  Recipes.Output.measurable_chainClock_eval
    (x := fun ω => Recipes.Output.horizontal I o
      (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω))
    (A := fun ω => Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω)
    (P := fun ω => Closure.Output.localPartition hPF hp hMoment hμ R I M o ω)
    (fun z => (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane z) 0)
    (measurable_localChain_vertex hPF hp hMoment hμ I R hR M o hS hF) (fun _ _ => rfl)
    (measurable_localChain_blockStart hPF hp hMoment hμ I R hR M o hS hF)
    (Recipes.Output.measurable_chain_blockIndex hS hF (Recipes.Output.clusterGap_ge R)
      Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
      (Recipes.Output.clusterMargin_pos R).le
      (Recipes.Output.clusterLength_nonneg R)
      fun ω => Closure.Output.primaryVertex_injective I o ω)
    (measurable_localBoundary hPF hp hMoment hμ I R M o hS hF) _ _ u

theorem measurable_localOutput_of :
    Measurable fun ω => (Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω).1 :=
  Recipes.Output.measurable_withClock
    (A := fun ω => Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω)
    (measurable_localChain_vertex hPF hp hMoment hμ I R hR M o hS hF)
    (fun ω => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock)
    (measurable_localClock hPF hp hMoment hμ I R hR M o hS hF)
    (fun ω => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_monotone)
    (fun ω =>
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.1)
    (fun ω =>
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.2)

/-- The anchors of the localized output record are measurable. -/
theorem measurable_localAnchor (k : ℤ) :
    Measurable fun ω => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).anchor k := by
  have hN := Recipes.Output.measurable_origin
    (A := fun ω => Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω)
    (fun ω => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock)
    (measurable_localClock hPF hp hMoment hμ I R hR M o hS hF)
    (fun ω => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_monotone)
    (fun ω =>
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.1)
    (fun ω =>
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.2)
  have hs := measurable_localChain_blockStart hPF hp hMoment hμ I R hR M o hS hF k
  exact ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hs).sub
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hN)

end Carrier

/-- **U8.** The localized output is a measurable walk-valued function of the world. -/
theorem localOutput_measurable (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    Measurable fun ω => (Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω).1 :=
  measurable_localOutput_of hPF hp hMoment hμ I R hR M o
    (localPiecesMeasurable hPF hp hMoment hμ I o) (measurable_localFlags hPF hp hMoment hμ I M o)

/-- The localized charges are measurable (the charge recipe of measurable localized fields). -/
theorem measurable_localCharge (I : Run P p S) (R : ℕ) (M : ℝ) (o : Fin 2) (j : ℤ) :
    Measurable fun ω => Closure.Output.localCharge hPF hp hMoment hμ R I M o j ω :=
  Recipes.Output.measurable_slotCharge (fun j => measurable_localZ hPF hp hMoment hμ I o j)
    (fun j => measurable_localTransition hPF hp hMoment hμ I o 0 j)
    (fun j => measurable_localTransition hPF hp hMoment hμ I o 1 j)
    (fun j => measurable_localSpare hPF hp hMoment hμ I o j) _ M R j

/-- **The endpoint remainders of the localized output record are a.e. strongly measurable**
(`Recipes.Output.measurable_endpointRemainder` with the localized output, partition, anchors and
charges, and the aligned cut gauges). -/
theorem localRemainder_aestronglyMeasurable (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2) (i : ℤ) :
    AEStronglyMeasurable (fun ω => Deterministic.Replacement.endpointRemainder I.f.h
      (World.weights ω)
      (Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω)
      (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).partition
      (fun k => (Closure.Output.localCarrier hPF hp hMoment hμ R hR I M o ω).anchor k)
      (fun j => Closure.Improvement.cutGauge hPF hp hMoment hμ I o j ω)
      (fun j => Closure.Output.localCharge hPF hp hMoment hμ R I M o j ω) I.β i) (I.Q F) := by
  have hS := localPiecesMeasurable hPF hp hMoment hμ I o
  have hF := measurable_localFlags hPF hp hMoment hμ I M o
  have hW : Measurable fun ω => Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω :=
    (localOutput_measurable hPF hp hMoment hμ I R hR M o).subtype_mk
  exact (Recipes.Output.measurable_endpointRemainder I.f.h World.measurable_weights hW
    (measurable_localBoundary hPF hp hMoment hμ I R M o hS hF)
    (measurable_localAnchor hPF hp hMoment hμ I R hR M o hS hF)
    (fun j => measurable_cutGauge hPF hp hMoment hμ I o j)
    (fun j => measurable_localCharge hPF hp hMoment hμ I R M o j) I.β i).aestronglyMeasurable

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
