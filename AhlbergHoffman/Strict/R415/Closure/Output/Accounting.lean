/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Roads
public import AhlbergHoffman.Strict.R415.Closure.Output.ChargeParts
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CutGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.CarrierShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.PrimaryCost
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRoutes

/-! # Exact accounting on the localized `carrier`

Statements about the aligned `carrier` `Closure.Output.carrier`, its own partition and tests, and
the aligned cut gauges `Closure.Improvement.cutGauge`, and the definition `accountingInputs_aligned`
producing exactly
`Integrator.AccountingInputs I (localFields … D) R hR (localCarrier …) (cutGauge …)`.

**Localization.** The record's `carrier`, output and charge are the localized ones. Every
accounting clause except `remainder_measurable` is an almost-sure or integrability statement,
proved for the aligned `carrier` and passed to the localized one through the almost-sure agreement
of the two `carrier`s and `ae_local_eq` (at `ω` and at the slot-shifted world). The a.e. measurability of
the remainders is restated for the localized `carrier`, whose measurability chain is the one
kept. The gauges stay the aligned cut gauges `cutGauge`.

The `carrier`'s tests are the charge tests AND the existence of the transition routes; the a.s.
existence of every route (`ae_routes`) makes them the charge tests. The local charge identity
(`ae_localCharge`) is an exact equality of the actual whole-piece costs, in original units after
division by `β`, with the stationary charge; no inequality replaces it (`H8` is an exact mean
identity). In the existing recipes the `carrier` selects Primary's link while the charge uses
`Links.X`; here both use the class of `Links.X`.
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

/-- **The local charge identity** (`localCharge`). Almost surely, for every slot, the `carrier`'s
actual local charge with the aligned cut gauges equals the aligned charge recipe: the tests agree
(`ae_routes`), the primary costs are `Z` (`ae_primaryCost`), and every accepted merged replacement
costs `C^-_{a−B} + Σ_{k ∈ [a−B+64, b+B+1−64)} spare_k + C^+_{b+B}` by exact telescoping through the
two transitions and the spare gauge, transitions in `T_t` and spare portions in the spare tube
having original costs. Uses `ae_primaryCost`, `ae_routes` and `ae_localCharge_of_parts`. -/
theorem ae_localCharge (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      (carrier hPF hp hMoment hμ R hR I M o ω).localCharge I.f.h (World.weights ω)
          (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
        alignedCharge hPF hp hMoment hμ R I M o j ω := by
  exact ChargeParts.ae_localCharge_of_parts hPF hp hMoment hμ S I hI R hR M o

/-- **Measurability of the remainders** (`remainder_measurable`, restated for the localized
`carrier`). Version of `measurable_endpointRemainder` for the localized `carrier`, with the
measurability of its boundaries and anchors, from the
measurability of the localized tests and pieces (`piecesMeasurable_local`), the measurability of
the cut gauges and of the localized charges. -/
theorem aestronglyMeasurable_localRemainder (S : Schedule μ) (I : Run P p S)
    (_hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (i : ℤ) :
    AEStronglyMeasurable (fun ω => endpointRemainder I.f.h (World.weights ω)
      (localOutput hPF hp hMoment hμ R hR I M o ω)
      (localCarrier hPF hp hMoment hμ R hR I M o ω).partition
      (fun k => (localCarrier hPF hp hMoment hμ R hR I M o ω).anchor k)
      (fun j => Closure.Improvement.cutGauge hPF hp hMoment hμ I o j ω)
      (fun j => localCharge hPF hp hMoment hμ R I M o j ω) I.β i) (I.Q F) := by
  exact Proofs.PilotPrimary.localRemainder_aestronglyMeasurable hPF hp hMoment hμ I R hR M o i

/-- **Integrability of the cut gauges** (`gauge_integrable`). The aligned cut gauges `g_i` are
integrable: integrable anchor gauges and an interpolation over one marked wall period whose raw
costs are integrable. Uses the finite-cell comparison, the corrected-period bound and
measurability. -/
theorem integrable_cutGauge (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) (j : ℤ) :
    Integrable (Closure.Improvement.cutGauge hPF hp hMoment hμ I o j) (I.Q F) := by
  exact Proofs.PilotOutput.integrable_cutGauge_of hPF hp hMoment hμ
    (Closure.Improvement.labelPeriod_bound hPF hp hMoment hμ)
    (Closure.Improvement.measurable_fields hPF hp hMoment hμ) S I hI o j

/-- **Displacement** (`displacement`). One deterministic bound, for a fixed run, cap and direction, on
the two within-block `h`-displacements of the aligned output (it may depend on `n`, the cap and
`R`). Version of `OutputCarrier.disp_le_of_tracking` and the block-span
bound `outputPartition_span`. -/
theorem ae_displacement (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∃ H : ℝ, ∀ᵐ ω ∂I.Q F, ∀ i,
      |I.f.h (walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω)
          ((carrier hPF hp hMoment hμ R hR I M o ω).anchor
            (cutBlock (carrier hPF hp hMoment hμ R hR I M o ω).partition i + 1)) -
        walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω)
          ((carrier hPF hp hMoment hμ R hR I M o ω).anchor
            (cutBlock (carrier hPF hp hMoment hμ R hR I M o ω).partition i)))| ≤ H ∧
      |I.f.h (walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω)
          (cutParameter (alignedOutput hPF hp hMoment hμ R hR I M o ω) i) -
        walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω)
          ((carrier hPF hp hMoment hμ R hR I M o ω).anchor
            (cutBlock (carrier hPF hp hMoment hμ R hR I M o ω).partition i)))| ≤ H := by
  obtain ⟨CTr, hCTr⟩ := ae_tracking hPF hp hMoment hμ
  refine ⟨dispBound R I.f.h I.plan.g.frame (I.n : ℝ) (outputDirection I.plan.g o)
    (CTr.at I * (I.plan.g.s : ℝ)), ?_⟩
  filter_upwards [hCTr S I hI R hR M o] with ω hω i
  exact (carrier hPF hp hMoment hμ R hR I M o ω).carrier.disp_le_of_tracking I.f.h
    I.plan.g.frame (by exact_mod_cast I.n.pos) _ _ hω i

/-- **Covariance** (`covariance`, under the SAME slot shift). Almost surely the `carrier` partition,
its block anchors, the output walk and clock, the cut gauges and the charges are jointly covariant
under `Output.slotShift I o k`, with one occurrence shift `l` and the weight shift `z = k·period`.
Uses the covariance of the pieces (piece shifts at `z = k·period`), the covariance of the charge
inputs, the almost-sure covariance of the charges under the slot shift and
`Output.weights_slotShift`; version of the covariance of `outputOnWorld` from its pieces and of
`replacementPartition_boundary_shift`. The chosen labels are stationary. -/
theorem ae_carrier_covariant (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∃ l : ℤ, ∃ z : ℤ × ℤ,
      World.weights (slotShift I o k ω) = Shape.shift z (World.weights ω) ∧
      (∀ j, (carrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).partition.block j =
        (((carrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).1 - k,
          ((carrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).2 - k)) ∧
      (∀ j, (carrier hPF hp hMoment hμ R hR I M o ω).anchor
          (j + (carrier hPF hp hMoment hμ R hR I M o ω).partition.index k) =
        (carrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).anchor j + l) ∧
      (∀ j, (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + l) =
        (alignedOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.1 j + z) ∧
      (∀ u : ℝ, (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 (u + l) =
        (alignedOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.2 u + (k : ℝ)) ∧
      (∀ j, Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + k) ω =
        Closure.Improvement.cutGauge hPF hp hMoment hμ I o j (slotShift I o k ω)) ∧
      (∀ j, alignedCharge hPF hp hMoment hμ R I M o (j + k) ω =
        alignedCharge hPF hp hMoment hμ R I M o j (slotShift I o k ω)) := by
  exact Proofs.PilotOutput.carrier_covariant_of hPF hp hMoment hμ
    (ae_piecesShift hPF hp hMoment hμ) (Closure.Improvement.slot_covariant hPF hp hMoment hμ)
    (Closure.Improvement.ae_road_slotShift hPF)
    (Closure.Improvement.ae_phasedGauge_slotShift hPF hp hMoment hμ) S I hI R hR M o k

/-- **The accounting inputs (`Integrator.AccountingInputs`) for the localized `carrier`, field record
and the aligned cut gauges**, from the measurability of the remainders (localized), the
integrability of the cut gauges and, through the agreement of the two `carrier`s and `ae_local_eq`, the
local charge identity, the displacement bound and the covariance (at `ω` and at the slot-shifted
world, `Output.measurePreserving_slotShift`). -/
theorem accountingInputs_aligned (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) {κ : Access.AccessConstants}
    (D : RecipeData I κ R hR) :
    AccountingInputs (F := F) I (localFields hPF hp hMoment hμ R hR I D) R hR
      (localCarrier hPF hp hMoment hμ R hR I)
      (Closure.Improvement.cutGauge hPF hp hMoment hμ I) := by
  have hC := ae_localCarrier_eq hPF hp hMoment hμ S I hI R hR
  have hE := ae_localOutput_eq hPF hp hMoment hμ S I hI R hR
  have hQ := ae_localCharge_eq hPF hp hMoment hμ S I hI R
  refine ⟨fun M _ o => ?_,
    fun M _ o i => aestronglyMeasurable_localRemainder hPF hp hMoment hμ S I hI R hR M o i,
    fun o j => integrable_cutGauge hPF hp hMoment hμ S I hI o j, fun M _ o => ?_,
    fun M _ o k => ?_⟩
  · have key : ∀ᵐ ω ∂I.Q F, ∀ j,
        (localCarrier hPF hp hMoment hμ R hR I M o ω).localCharge I.f.h (World.weights ω)
            (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω) I.β j =
          localCharge hPF hp hMoment hμ R I M o j ω := by
      filter_upwards [ae_localCharge hPF hp hMoment hμ S I hI R hR M o, hC, hQ]
        with ω h hc hq j
      rw [hc M o, hq M o j]
      exact h j
    exact key
  · obtain ⟨H, hH⟩ := ae_displacement hPF hp hMoment hμ S I hI R hR M o
    have key : ∀ᵐ ω ∂I.Q F, ∀ i,
        |I.f.h (walkPoint (localOutput hPF hp hMoment hμ R hR I M o ω)
            ((localCarrier hPF hp hMoment hμ R hR I M o ω).anchor
              (cutBlock (localCarrier hPF hp hMoment hμ R hR I M o ω).partition i + 1)) -
          walkPoint (localOutput hPF hp hMoment hμ R hR I M o ω)
            ((localCarrier hPF hp hMoment hμ R hR I M o ω).anchor
              (cutBlock (localCarrier hPF hp hMoment hμ R hR I M o ω).partition i)))| ≤ H ∧
        |I.f.h (walkPoint (localOutput hPF hp hMoment hμ R hR I M o ω)
            (cutParameter (localOutput hPF hp hMoment hμ R hR I M o ω) i) -
          walkPoint (localOutput hPF hp hMoment hμ R hR I M o ω)
            ((localCarrier hPF hp hMoment hμ R hR I M o ω).anchor
              (cutBlock (localCarrier hPF hp hMoment hμ R hR I M o ω).partition i)))| ≤ H := by
      filter_upwards [hH, hC, hE] with ω h hc he i
      rw [hc M o, he M o]
      exact h i
    exact ⟨H, key⟩
  · have hθ := (measurePreserving_slotShift hPF I o k).quasiMeasurePreserving
    have hC' := hθ.ae hC
    have hE' := hθ.ae hE
    have hQ' := hθ.ae hQ
    have key : ∀ᵐ ω ∂I.Q F, ∃ l : ℤ, ∃ z : ℤ × ℤ,
        World.weights (slotShift I o k ω) = Shape.shift z (World.weights ω) ∧
        (∀ j, (localCarrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).partition.block j =
          (((localCarrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).1 - k,
            ((localCarrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).2 - k)) ∧
        (∀ j, (localCarrier hPF hp hMoment hμ R hR I M o ω).anchor
            (j + (localCarrier hPF hp hMoment hμ R hR I M o ω).partition.index k) =
          (localCarrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).anchor j + l) ∧
        (∀ j, (localOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + l) =
          (localOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.1 j + z) ∧
        (∀ u : ℝ, (localOutput hPF hp hMoment hμ R hR I M o ω).1.2 (u + l) =
          (localOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.2 u + (k : ℝ)) ∧
        (∀ j, Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + k) ω =
          Closure.Improvement.cutGauge hPF hp hMoment hμ I o j (slotShift I o k ω)) ∧
        (∀ j, localCharge hPF hp hMoment hμ R I M o (j + k) ω =
          localCharge hPF hp hMoment hμ R I M o j (slotShift I o k ω)) := by
      filter_upwards [ae_carrier_covariant hPF hp hMoment hμ S I hI R hR M o k, hC, hC', hE, hE',
        hQ, hQ'] with ω h hc hc' he he' hq hq'
      rw [hc M o, hc' M o, he M o, he' M o]
      simp only [hq M o, hq' M o]
      exact h
    exact key

/-- **`H8` from `AccountingInputs`, for any construction and `carrier`**, with the
integrator's measure-preserving `Output.slotShift`. -/
theorem h8_of_accountingInputs (S : Construction P p μ) (hPF : IsIIDWeights P F)
    (R : Run P p S.schedule → ℕ) (hR : ∀ I, 64 ≤ R I)
    (carrier : (I : Run P p S.schedule) → ℝ → Fin 2 → I.Ω → BundledCarrier (R I) (hR I))
    (gauge : (I : Run P p S.schedule) → Fin 2 → ℤ → I.Ω → ℝ)
    (houtput : ∀ I, (S.fields I).output = output I (R I) (hR I) (carrier I))
    (hacc : ∀ I, AccountingInputs (F := F) I (S.fields I) (R I) (hR I) (carrier I) (gauge I))
    (hcharge : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      Integrable ((S.fields I).charge M o i) (I.Q F)) :
    H8 (F := F) S :=
  h8_of_carrier S R hR carrier gauge houtput (fun I => (hacc I).localCharge)
    (fun I => slotShift I) (fun I o k => measurePreserving_slotShift hPF I o k) hcharge
    (fun I => (hacc I).remainder_measurable) (fun I => (hacc I).gauge_integrable)
    (fun I => (hacc I).displacement) (fun I => (hacc I).covariance)

/-- **Integrable localized charges** (the `hcharge` input of `h8_of_accountingInputs` and of `H6`,
for the record's `charge = localCharge`): `Output.integrable_slotCharge` with the measurability
of the localized fields, the `Z` moments (the primary minimum bound, through `ae_local_eq`) and the
spare integrability of `foreignEstimates_aligned` (through `ae_local_eq`). It does not use the
locality statements. -/
theorem integrable_localCharge : ∃ CV : Closure.Improvement.StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I → 0 ≤ I.plan.Kδ →
      CV.at I ≤ I.constants.CV → ∀ (R : ℕ) (M : ℝ) (o : Fin 2) (i : ℤ),
        Integrable (localCharge hPF hp hMoment hμ R I M o i) (I.Q F) := by
  obtain ⟨CV, hCV⟩ := Closure.Improvement.foreignEstimates_aligned hPF hp hMoment hμ (F := F)
  obtain ⟨C₀, hC₀⟩ := Closure.Improvement.primaryMinimum_bound hPF hp hMoment hμ (F := F)
  refine ⟨CV, fun S I hI hK hc R M o i => ?_⟩
  have hm := Closure.Improvement.measurable_localFields hPF hp hMoment hμ (F := F) S I o
  have hZ : ∀ j, Measurable (localZ hPF hp hMoment hμ I o j) := fun j =>
    (hm j).1.min ((((hm j).2.2.2.2.2.2 (Links.primaryLink I o)).div_const I.β).add (hm j).2.1)
  exact integrable_slotCharge hZ (fun j => (hm j).2.2.2.2.1 0) (fun j => (hm j).2.2.2.2.1 1)
    (fun j => (hm j).2.2.2.1)
    (fun j => (hC₀ S I hI o j).1.congr
      (Closure.Improvement.ae_localPrimaryMinimum_eq hPF hp hMoment hμ S I hI o j).symm)
    ((hCV S I hI hc).integrable_spare o) hK M R i

end AhlbergHoffman.Strict.R415.Closure.Output
