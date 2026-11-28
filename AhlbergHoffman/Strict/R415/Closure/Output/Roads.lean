/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalityParts

public import AhlbergHoffman.Strict.R415.Closure.Output.TrackingParts

public import AhlbergHoffman.Strict.R415.Closure.Output.PieceCovarianceAssembly

public import AhlbergHoffman.Strict.R415.Closure.Output.SelectedLinks
public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Output.OnWorld
public import AhlbergHoffman.Strict.R415.Integrator.OwnerInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.Routes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.PrimaryPieces
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.OutputMeasurable
public import AhlbergHoffman.Strict.R415.Closure.Output.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Output.PiecesOffset
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.OutputShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalPieces
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalOutput
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalRecords
public import AhlbergHoffman.Strict.R415.Closure.Output.ChargeParts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CutGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.PeriodCost

/-! # The localized output is a world road

Statements about the aligned output `Closure.Output.alignedOutput`, the localized output
`Closure.Output.localOutput` and their pieces, and the theorem `worldRoadInputs_aligned` producing
exactly `Integrator.WorldRoadInputs I (localFields … D)` from them.

**Localization.** The record's output is the localized one (`LocalCarrier.lean`). Its exact clauses
are restated for it: measurability of the pieces and of the rule (`measurable_localPrimaryPieces`,
`measurable_localTransitionPieces`, `measurable_localOutput`, with `measurableSet_localSelectedCode`
and `measurable_localTests` of `LocalBridge.lean`), tube agreement of the pieces and tube locality
of the records (`localPiecesAgree`, `localOutput_local`), and the finite period mean
(`integrable_localPeriodCost`). Tracking (`ae_tracking`) and covariance (`ae_piecesShift`,
`ae_alignedOutput_covariant`) stay stated for the aligned output and pass to the localized one
through the almost-sure agreement of the two `carrier`s. `measurable_tests` is superseded by
`measurable_localTests` (it has no consumer left); `measurable_spareRoad` is unchanged.

The statements are split as follows: piece measurability (the twelve clauses of
`Output.PiecesMeasurable`, in four groups), chain geometry and tracking, piece agreement
on tube-agreeing worlds and record locality, piece shifts and covariance, finite period means.
The piece-to-output reductions are those of `Recipes/Output`, proved there for the existing
`carrier` on the existing Primary roads; for the aligned `carrier` they are versions of the
same proofs.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Measurability of the pieces (`PiecesMeasurable`, twelve clauses in four groups) -/

/-- **Measurable `carrier` tests** (`Um_meas`, `Up_meas`). The `carrier`'s tests are the
aligned charge tests and the existence of the transition routes, a countable union of
measurable code events.
Uses the measurability of the fields and of the selected code (`measurableSet_selectedCode`). -/
theorem measurable_tests (S : Schedule μ) (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => incomingTest hPF hp hMoment hμ I o ω j) ∧
      Measurable (fun ω => outgoingTest hPF hp hMoment hμ I o ω j) := by
  exact Proofs.PilotOutput.tests_measurable hPF hp hMoment hμ
    (Closure.Improvement.measurable_fields hPF hp hMoment hμ) I o j

/-- **Measurable localized primary pieces** (`vertex`, `primary_length`, `primary_vertex`;
restated for the localized `carrier`). The bounded cut vertices and the localized
tie-rule primary walks are countable-valued measurable selections (the masked tie-rule costs are
measurable, the localized selection is `measurableSet_localSelectedCode`). Uses the measurability
of the localized fields. -/
theorem measurable_localPrimaryPieces (S : Schedule μ) (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => (localPieces hPF hp hMoment hμ I o ω).vertex j) ∧
      Measurable (fun ω => ((localPieces hPF hp hMoment hμ I o ω).primary j).length) ∧
      ∀ m : ℕ,
        Measurable (fun ω => ((localPieces hPF hp hMoment hμ I o ω).primary j).getVert m) := by
  exact Proofs.PilotPrimary.localPrimaryPieces_measurable hPF hp hMoment hμ I o j

/-- **Measurable spare road** (`spare`): roads on the world (`Gauges.road` selector over the
stored phase). -/
theorem measurable_spareRoad (S : Schedule μ) (I : Run P p S) (o : Fin 2) (q : ℤ) :
    Measurable (fun ω => (Closure.Improvement.spareRoad I o ω).1.1 q) := by
  exact Recipes.Primary.measurable_vertex (Recipes.Integrator.measurable_road I _ _)
    measurable_const

/-- **Measurable localized transition records** (`incoming_*`, `outgoing_*`, six clauses with
defaults off their tests; restated for the localized `carrier`). Uses the measurability of the
localized fields, of the localized selection and of the localized tests. -/
theorem measurable_localTransitionPieces (S : Schedule μ) (I : Run P p S) (o : Fin 2) (j : ℤ) :
    (Measurable fun ω => if h : localIncomingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence else 0) ∧
    (Measurable fun ω => if h : localIncomingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).incoming j h).path.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω => if h : localIncomingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).incoming j h).path.getVert m else 0) ∧
    (Measurable fun ω => if h : localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence else 0) ∧
    (Measurable fun ω => if h : localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω => if h : localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.getVert m else 0) := by
  exact Proofs.PilotPrimary.localTransitionPieces_measurable hPF hp hMoment hμ I o j

/-- `PiecesMeasurable` of the localized pieces, assembled from the measurability of the tests, the
primary pieces, the spare road and the transition records. -/
theorem piecesMeasurable_local (S : Schedule μ) (I : Run P p S) (o : Fin 2) :
    PiecesMeasurable (fun ω => localPieces hPF hp hMoment hμ I o ω) where
  Um_meas j := (measurable_localTests hPF hp hMoment hμ S I o j).1
  Up_meas j := (measurable_localTests hPF hp hMoment hμ S I o j).2
  vertex j := (measurable_localPrimaryPieces hPF hp hMoment hμ S I o j).1
  primary_length j := (measurable_localPrimaryPieces hPF hp hMoment hμ S I o j).2.1
  primary_vertex j m := (measurable_localPrimaryPieces hPF hp hMoment hμ S I o j).2.2 m
  spare q := measurable_spareRoad S I o q
  incoming_occurrence j := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).1
  incoming_length j := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).2.1
  incoming_vertex j m := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).2.2.1 m
  outgoing_occurrence j := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).2.2.2.1
  outgoing_length j := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).2.2.2.2.1
  outgoing_vertex j m := (measurable_localTransitionPieces hPF hp hMoment hμ S I o j).2.2.2.2.2 m

/-! ### The five world-road clauses -/

/-- **Measurability of the rule** (`measurable_rule`, restated for the localized output). The
localized output is a measurable walk-valued function of the world. The proof follows that of the
measurability of the output on the world roads (`ClockMeasurability.lean`), for the localized
`carrier`, from `piecesMeasurable_local` and measurable localized flags. -/
theorem measurable_localOutput (S : Schedule μ) (I : Run P p S) (R : ℕ) (hR : 64 ≤ R)
    (M : ℝ) (o : Fin 2) :
    Measurable fun ω => (localOutput hPF hp hMoment hμ R hR I M o ω).1 := by
  exact Proofs.PilotPrimary.localOutput_measurable hPF hp hMoment hμ I R hR M o

/-- **Tracking** (`tracking`). Almost surely the aligned output tracks its nominal line within
`C_tr s`, with `C_tr` structural: block-start vertices near their levels, drawdown `≤ s/20 + O(r)`
on each primary slot and transition, vertical deviation `O(s)` (transitions between the two
baseline offsets), spare pieces at offset `10 s`; then the affinely adjusted running maximum.
Uses the meeting statements for the cuts and the transitions, the selected-link statement
and `ae_routes`. Version of `tracking_of_blockClocks` (`CarrierTracking.lean`) with the aligned
chain geometry. -/
theorem ae_tracking : ∃ CTr : Closure.Improvement.StructuralConstant μ, ∀ (S : Schedule μ)
    (I : Run P p S), Closure.Improvement.Side I → ∀ (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2),
      ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
        ‖I.plan.g.frame ((1 / (I.n : ℝ)) • walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω) u -
          (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 u • outputDirection I.plan.g o)‖ ≤
            CTr.at I * (I.plan.g.s : ℝ) := by
  exact TrackingParts.ae_tracking_of_parts hPF hp hMoment hμ

/-- **Piece agreement on tube-agreeing worlds** (`localPiecesAgree`; restated for the localized
`carrier`: for the aligned `carrier` it is false, its decisions read costs along roads that leave
every tube on a null set). Two worlds agreeing on the primitives of the world tube of a window agree,
on a slot window covering it with the masking margins, in their localized flags and pieces
(tests, vertices, primary walks, spare road and transition records), up to ONE common
renumbering `q ↦ q + d` of the spare road's occurrences (`PiecesAgreeOffsetOn`:
occurrence numbers count from the road's origin, so a far change of the spare path renumbers them,
while its records near the window agree). The radius is a function of `H` and the cluster radius
`R` only. Exact: every decision reads the environment on its box, and window records are functions
of their tube inputs (`AdmissibleRoad.locality`, everywhere); `d` is the difference of the
two spare occurrence numbers at the left end of the spare window, and the canonical meetings and
`cutParameter` fallbacks commute with the renumbering. Uses the locality statements for the
localized flags and tests and the input-road locality. -/
theorem localPiecesAgree : ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (M : ℝ) (o : Fin 2) (L : ℝ), ROut I.plan.H R ≤ L →
      ∀ a b : ℝ, a ≤ b → ∀ ω ω' : I.Ω,
      (∀ q ∈ worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
          (outputDirection I.plan.g o) L a b, ω q = ω' q) →
        ∃ s₀ s₁ q₀ q₁ d : ℤ, ((s₀ + maskRadius R + spanBound R : ℤ) : ℝ) < a ∧
          b < ((s₁ - maskRadius R - 2 * spanBound R : ℤ) : ℝ) ∧
          (∀ j ∈ Icc s₀ s₁, carrierFlag I (localZ hPF hp hMoment hμ I) M o ω' j ↔
            carrierFlag I (localZ hPF hp hMoment hμ I) M o ω j) ∧
          PiecesAgreeOffsetOn (localPieces hPF hp hMoment hμ I o ω)
            (localPieces hPF hp hMoment hμ I o ω') s₀ s₁ q₀ q₁ d := by
  exact LocalityParts.localPiecesAgree_of_parts hPF hp hMoment hμ

/-- **Locality** (`locality`, restated for the localized output). Window records of the
localized output are measurable for the world tube of radius `ROut` (and every larger radius).
Version of the equality of output records from the agreement of the pieces
(`Proofs.PilotPrimary.localOutput_records_eq_of_agree`), of `measurable_roadRecord_of_agree`
(OnWorld.lean) and of `Output.measurable_observation_of_agree` for
the localized `carrier`, from `measurable_localOutput` and `localPiecesAgree`. Since
`localPiecesAgree` agrees only up to a spare renumbering, the
records theorem is stated for `PiecesAgreeOffsetOn` through
`walkShift_blockPath_offset` (with `walkShift_replacementWalk_offset`,
`walkShift_forwardPortion_offset`, `PiecesOffset.lean`); the records are relative, so the
statement is unchanged. -/
theorem localOutput_local : ∃ ROut : ℕ → ℕ → ℝ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (L : ℝ),
      ROut I.plan.H R ≤ L → ∀ (a b : ℝ) (hab : a ≤ b),
        Measurable[World.observation (worldTube I.U I.periods I.plan.phaseSize I.n
          I.plan.g.frame (outputDirection I.plan.g o) L a b), borel _]
          (fun ω => roadRecord (localOutput hPF hp hMoment hμ R hR I M o ω) a b hab) := by
  obtain ⟨ROut, h10⟩ := localPiecesAgree hPF hp hMoment hμ
  refine ⟨ROut, fun S I hI R hR M o L hL a b hab => ?_⟩
  refine measurable_roadRecord_of_agree (measurable_localOutput hPF hp hMoment hμ S I R hR M o) _
    a b hab (fun ω ω' hω => ?_)
  obtain ⟨s₀, s₁, q₀, q₁, d, hs₀, hs₁, hF, hS⟩ := h10 S I hI R M o L hL a b hab ω ω' hω
  exact Proofs.PilotPrimary.localOutput_records_eq_of_agree hPF hp hMoment hμ I R hR M o ω ω'
    hF hS a b hab hs₀ hs₁

/-- **Piece shifts.** Almost surely, under the world shift by `i` periods
(translating the per-slot transition starts), the flags are re-indexed by `i` and the pieces are the
translated pieces (`Output.PiecesShift`), with the spare occurrences re-indexed. Uses the joint
covariance under the slot shift (flags), the covariance of the selection
(`ae_selectedCode_covariant`) and the identification of baselines with label roads (baselines are
classes modulo the period). The rule commutes with translation. -/
theorem ae_piecesShift (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
        (∀ j, carrierFlag I (alignedZ hPF hp hMoment hμ I) M o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω) j ↔
          carrierFlag I (alignedZ hPF hp hMoment hμ I) M o ω (j + i)) ∧
        ∃ m : ℤ, PiecesShift (pieces hPF hp hMoment hμ I o ω)
          (pieces hPF hp hMoment hμ I o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)) i z m := by
  exact piecesShift_of_split hPF hp hMoment hμ S I hI M o

/-- **Covariance** (`covariance`). Almost surely the aligned output is covariant under every lattice
period shift of the world. Version of the covariance of `outputOnWorld` from its pieces for the
aligned `carrier`, from the piece shifts. -/
theorem ae_alignedOutput_covariant (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
        ∃ k : ℤ, (∀ j : ℤ, (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + k) =
            (alignedOutput hPF hp hMoment hμ R hR I M o
              (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.1 j + z) ∧
          ∀ t : ℝ, (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 (t + k) =
            (alignedOutput hPF hp hMoment hμ R hR I M o
              (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.2 t + i := by
  exact Proofs.PilotOutput.alignedOutput_covariant_of hPF hp hMoment hμ
    (fun S I hI M o => ae_piecesShift hPF hp hMoment hμ S I hI M o) S I hI R hR M o

/-- **Finite period mean** (`finite_period_mean`, restated for the localized output). Each actual
period cost of the localized output is integrable at fixed `n` (not uniformly in `n`): the
whole-block identity, integrable charges and cut gauges, bounded block spans and the a.s.
displacement bound. Version of the integrability of the period costs of `outputOnWorld`
(OnWorld.lean) for the
localized `carrier`, from the measurability of the rule and, through the agreement of the two
`carrier`s, `ae_tracking`, `ae_localCharge`, `integrable_cutGauge`, `displacement` and the charge
integrability of the replacement inputs. -/
theorem integrable_localPeriodCost (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (hK : 0 ≤ I.plan.Kδ) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2) (i : ℤ) :
    Integrable
      (fun ω => roadPeriodCost (World.weights ω) (localOutput hPF hp hMoment hμ R hR I M o ω) i)
      (I.Q F) := by
  obtain ⟨CTr, hCTr⟩ := ae_tracking hPF hp hMoment hμ (F := F)
  obtain ⟨Cg, hCg⟩ := Closure.Improvement.labelPeriod_bound hPF hp hMoment hμ (F := F)
  obtain ⟨C₀, hC₀⟩ := Closure.Improvement.primaryMinimum_bound hPF hp hMoment hμ (F := F)
  have hm := fun j => Closure.Improvement.measurable_fields hPF hp hMoment hμ (F := F) S I o j
  have hspare : ∀ j, Integrable (Closure.Improvement.spare hPF hp hMoment hμ I o j) (I.Q F) := by
    intro j
    rw [Closure.Improvement.spare_eq_labelPeriodCost hPF hp hMoment hμ I hI o j]
    exact (hCg S I hI (Closure.Improvement.spareComparisonKey o)
      (Closure.Improvement.spareCopy I o) j).1.div_const _
  have hcharge : ∀ j, Integrable (alignedCharge hPF hp hMoment hμ R I M o j) (I.Q F) := fun j =>
    integrable_slotCharge
      (fun j => Proofs.PilotOutput.measurable_alignedZ hPF hp hMoment hμ
        (Closure.Improvement.measurable_fields hPF hp hMoment hμ) I o j)
      (fun j => (hm j).2.2.2.2.1 0) (fun j => (hm j).2.2.2.2.1 1) (fun j => (hm j).2.2.2.1)
      (fun j => (hC₀ S I hI o j).1) hspare hK M R j
  have hgauge : ∀ j, Integrable (Closure.Improvement.cutGauge hPF hp hMoment hμ I o j) (I.Q F) :=
    fun j => Proofs.PilotOutput.integrable_cutGauge_of hPF hp hMoment hμ
      (Closure.Improvement.labelPeriod_bound hPF hp hMoment hμ)
      (Closure.Improvement.measurable_fields hPF hp hMoment hμ) S I hI o j
  have hE := ae_localOutput_eq hPF hp hMoment hμ S I hI R hR
  refine (Proofs.PilotSlots.integrable_alignedPeriodCost_of hPF hp hMoment hμ I R hR M o
    (Proofs.PilotOutput.alignedOutput_measurable hPF hp hMoment hμ
      (Closure.Improvement.measurable_fields hPF hp hMoment hμ) I R hR M o)
    hcharge hgauge (ChargeParts.ae_localCharge_of_parts hPF hp hMoment hμ S I hI R hR M o) _
    (hCTr S I hI R hR M o) i).congr ?_
  filter_upwards [hE] with ω h
  rw [h M o]

/-- **The world-road inputs (`Integrator.WorldRoadInputs`) for the localized field record**,
with the structural `C_tr` and `R_out` produced first: measurability, tube locality
and the finite period mean from `measurable_localOutput`, `localOutput_local`,
`integrable_localPeriodCost` (localized); tracking and covariance from `ae_tracking`,
`ae_alignedOutput_covariant` (aligned output) through the almost-sure agreement of the two
`carrier`s, at `ω` and at every shifted world (the lattice
shifts preserve the world law, `Output.measurePreserving_worldShift`). -/
theorem worldRoadInputs_aligned :
    ∃ (CTr : Closure.Improvement.StructuralConstant μ) (ROut : ℕ → ℕ → ℝ),
      ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I → 0 ≤ I.plan.Kδ →
        ∀ (R : ℕ) (hR : 64 ≤ R) {κ : Access.AccessConstants} (D : RecipeData I κ R hR),
          CTr.at I ≤ I.constants.CTr → ROut I.plan.H R ≤ I.constants.ROut →
          WorldRoadInputs (F := F) I (localFields hPF hp hMoment hμ R hR I D) := by
  obtain ⟨CTr, hCTr⟩ := ae_tracking hPF hp hMoment hμ (F := F)
  obtain ⟨ROut, hROut⟩ := localOutput_local hPF hp hMoment hμ (F := F)
  refine ⟨CTr, ROut, fun S I hI hK R hR κ D hc hr => ?_⟩
  have hE := ae_localOutput_eq hPF hp hMoment hμ S I hI R hR
  refine ⟨fun M _ o => measurable_localOutput hPF hp hMoment hμ S I R hR M o,
    fun M _ o => ?_, fun M _ o a b hab => hROut S I hI R hR M o _ hr a b hab,
    fun M _ o => ?_,
    fun M _ o i => integrable_localPeriodCost hPF hp hMoment hμ S I hI hK R hR M o i⟩
  · have key : ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
        ‖I.plan.g.frame ((1 / (I.n : ℝ)) • walkPoint (localOutput hPF hp hMoment hμ R hR I M o ω) u -
          (localOutput hPF hp hMoment hμ R hR I M o ω).1.2 u • outputDirection I.plan.g o)‖ ≤
            I.constants.CTr * (I.plan.g.s : ℝ) := by
      filter_upwards [hCTr S I hI R hR M o, hE] with ω hω he u
      rw [he M o]
      exact (hω u).trans (mul_le_mul_of_nonneg_right hc (by exact_mod_cast I.plan.g.s_pos.le))
    exact key
  · have hs : ∀ᵐ ω ∂I.Q F, ∀ (z : ℤ × ℤ) (M : ℝ) (o : Fin 2),
        localOutput hPF hp hMoment hμ R hR I M o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω) =
          alignedOutput hPF hp hMoment hμ R hR I M o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω) :=
      ae_all_iff.mpr fun z =>
        (measurePreserving_worldShift I.U I.periods I.plan.phaseSize F hPF transitionKeyShift
          z).quasiMeasurePreserving.ae hE
    have key : ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
        toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
          ∃ k : ℤ, (∀ j : ℤ, (localOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + k) =
              (localOutput hPF hp hMoment hμ R hR I M o
                (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.1 j + z) ∧
            ∀ t : ℝ, (localOutput hPF hp hMoment hμ R hR I M o ω).1.2 (t + k) =
              (localOutput hPF hp hMoment hμ R hR I M o
                (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.2 t + i := by
      filter_upwards [ae_alignedOutput_covariant hPF hp hMoment hμ S I hI R hR M o, hE, hs]
        with ω hcov he hsω i z hz
      rw [he M o, hsω z M o]
      exact hcov i z hz
    exact key

/-- **H7 from `WorldRoadInputs`, for any construction**: the period
lattice is `Output.outputDirection_period_lattice`; the world key shift is
`Output.transitionKeyShift`. -/
theorem h7_of_worldRoadInputs (S : Construction P p μ) (hPF : IsIIDWeights P F)
    (h : ∀ I : Run P p S.schedule, WorldRoadInputs (F := F) I (S.fields I)) : H7 (F := F) S :=
  h7_of_worldRoads S hPF (fun _ => transitionKeyShift) fun I M hM o =>
    ⟨outputDirection_period_lattice I o, (h I).measurable_rule M hM o, (h I).tracking M hM o,
      (h I).locality M hM o, (h I).covariance M hM o, (h I).finite_period_mean M hM o⟩

end AhlbergHoffman.Strict.R415.Closure.Output
