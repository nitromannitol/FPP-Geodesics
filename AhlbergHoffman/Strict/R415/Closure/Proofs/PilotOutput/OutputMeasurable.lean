/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.PrimaryPieces
public import AhlbergHoffman.Strict.R415.Recipes.Output.ClockMeasurability
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import Mathlib.Tactic

/-! # Measurability of the aligned output

* The phased gauge of every label is measurable (a finite average of product kernels of
  measurable potentials, its window selected by the phase-determined registration), and the
  phased link infimum is the countable code minimum of `Recipes.Integrator.LinkCoding` shifted by
  the two center-gauge corrections; so the slot link `phasedX`, the aligned `Z` and the flags of the
  output record are measurable (with the baseline and the error). This is the argument of
  `Recipes/Primary/Measurable.lean`, with the phased gauge.
* `PiecesMeasurable` of the aligned pieces is assembled from the lemmas of `Fibers`, `SelectedCode`,
  `Routes` and `PrimaryPieces`.
* The output is then measurable by the argument for `Recipes.Output.outputOnWorld`
  (`ClockMeasurability.lean`), with the aligned chain, partition and output record.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The phased gauge and the phased slot link -/

theorem measurable_displacement (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable (Gauges.displacement I r) :=
  (measurable_of_countable (fun b : Fin (I.plan.phaseSize : ℕ) => Gauges.nominalOrigin I r +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) b)).comp
    (Gauges.measurable_phase I r)

theorem measurable_phasedRegistration (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) : Measurable (Closure.Improvement.phasedRegistration I a l) :=
  (measurable_of_countable (fun d : ℤ × ℤ =>
    ((⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).1 - 1/2⌉,
      ⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).2 -
          Gauges.phaseFraction I a - 1/2⌉) : ℤ × ℤ))).comp (measurable_displacement I l.2.1)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_kernel (I : Run P p S) (A : Set I.Coord) {f : I.Ω → ℝ} (hf : Measurable f) :
    Measurable (Access.signedKernel (I.Q F) A f) :=
  (Access.measurable_signedKernel _ A hf).mono (Access.coordinateObservation_le A) le_rfl

theorem measurable_referencePotential (I : Run P p S) (w : WorldKey)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Measurable (fun ω =>
      Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I w a z ω) ω) := by
  have hk : Measurable (fun ω => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2⌉) :=
    (measurable_of_countable (fun d : ℤ × ℤ => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane d)).2 - 1/2⌉)).comp (measurable_displacement I _)
  exact Recipes.Primary.measurable_select hk
    (F := fun k ω => Gauges.potential hPF hp hMoment hμ I
      (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w), k, 0) ω)
    (fun k => Recipes.Integrator.measurable_potential hPF hp hMoment hμ I _)

theorem measurable_phasedGauge (I : Run P p S) (l : I.Λ) :
    Measurable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) := by
  have hV := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
  unfold Closure.Improvement.phasedGauge
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  have key : ∀ z : ℤ × ℤ, Measurable (fun ω =>
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (Gauges.potential hPF hp hMoment hμ I l) ω +
        Access.signedKernel (I.Q F)
          ({i | Gauges.cell I (labelWorld l) a i ∈
              Fields.square (Closure.Improvement.phasedRadius I) z} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
              (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
                4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω -
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
              (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
                4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω) := by
    intro z
    have hΔ := (hV l).sub (measurable_referencePotential hPF hp hMoment hμ I (labelWorld l) a
      (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
        4 * (Closure.Improvement.phasedRadius I : ℤ))))
    exact ((measurable_kernel I _ (hV l)).add (measurable_kernel I _ hΔ)).sub
      (measurable_kernel I _ hΔ)
  exact Recipes.Primary.measurable_select (measurable_phasedRegistration I a l) key

theorem measurable_phasedInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω =>
      Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (World.measurable_environment _ _)
    (measurable_wall I w j)
    (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _) hu

theorem measurable_linksInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => Links.interpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (World.measurable_environment _ _)
    (measurable_wall I w j)
    (fun _ => Recipes.Integrator.measurable_gauge hPF hp hMoment hμ I _) hu

/-- The phased crossing cost is `Links.cost` plus a term independent of the crossing. -/
theorem phasedCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c =
      Links.cost hPF hp hMoment hμ I w j row ω c +
        ((Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
              (Links.center I w j row ω) -
            Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
          (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
              (Links.center I w (j + 1) row ω) -
            Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
              (Links.center I w (j + 1) row ω))) := by
  unfold Closure.Improvement.phasedCost Links.cost
  ring

/-- The real phased infimum is measurable, through the countable crossing codes. -/
theorem measurable_toReal_phasedInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (fun ω =>
      (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) := by
  set D : I.Ω → ℝ := fun ω =>
    (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
          (Links.center I w j row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
      (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω)) with hDdef
  have hc (k : ℤ) := Recipes.Integrator.LinkCoding.measurable_center I w k row
  have hD : Measurable D :=
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w j (hc j)).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w j (hc j))).sub
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (hc (j + 1))).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (hc (j + 1))))
  have heq : ∀ ω, Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω =
      ⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤ := by
    intro ω
    apply le_antisymm
    · apply le_iInf
      intro q
      split_ifs with hq
      · refine (iInf_le (fun c => (Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c :
          EReal)) (Recipes.Integrator.LinkCoding.realizeCode hPF hp hMoment hμ I w j row ω
            ⟨q, hq⟩)).trans_eq ?_
        rw [phasedCost_eq, ← Recipes.Integrator.LinkCoding.value_eq_cost_realizeCode]
      · exact le_top
    · apply le_iInf
      intro c
      obtain ⟨q, hq⟩ := Recipes.Integrator.LinkCoding.cover hPF hp hMoment hμ I w j row ω c
      refine (iInf_le _ q.val).trans ?_
      rw [ite_eq_left q.property, phasedCost_eq]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hm : Measurable (fun ω => ⨅ q : Recipes.Integrator.LinkCoding.Code,
      if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
        ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) : EReal)
      else ⊤) :=
    Measurable.iInf fun q => Measurable.ite
      (Recipes.Integrator.LinkCoding.measurableSet_eligible I w j row q)
      (measurable_coe_real_ereal.comp
        ((Recipes.Integrator.LinkCoding.measurable_value hPF hp hMoment hμ I w j row q).add hD))
      measurable_const
  have hfun : (fun ω => (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) =
      fun ω => (⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤).toReal := by
    funext ω
    rw [heq ω]
  rw [hfun]
  exact measurable_ereal_toReal.comp hm

theorem measurable_phasedX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Measurable (Closure.Improvement.phasedX hPF hp hMoment hμ I a i) :=
  measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ i _

/-! ### Flags and pieces -/

theorem measurable_alignedZ (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S) (o : Fin 2)
    (j : ℤ) : Measurable (Closure.Output.alignedZ hPF hp hMoment hμ I o j) :=
  (hI7 S I o j).1.min
    (((measurable_phasedX hPF hp hMoment hμ I (Links.primaryLink I o) j).div_const _).add
      (hI7 S I o j).2.1)

theorem measurable_flags (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S) (M : ℝ)
    (o : Fin 2) (j : ℤ) :
    Measurable fun ω =>
      Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω j :=
  measurableSet_setOfPred.mp
    (measurableSet_lt measurable_const (measurable_alignedZ hPF hp hMoment hμ hI7 I o j))

/-- `PiecesMeasurable` of the aligned pieces, from the helpers of U4–U7. -/
theorem piecesMeasurable (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S) (o : Fin 2) :
    Recipes.Output.PiecesMeasurable (fun ω => Closure.Output.pieces hPF hp hMoment hμ I o ω) where
  Um_meas j := (tests_measurable hPF hp hMoment hμ hI7 I o j).1
  Up_meas j := (tests_measurable hPF hp hMoment hμ hI7 I o j).2
  vertex j := (primaryPieces_measurable hPF hp hMoment hμ I o j).1
  primary_length j := (primaryPieces_measurable hPF hp hMoment hμ I o j).2.1
  primary_vertex j m := (primaryPieces_measurable hPF hp hMoment hμ I o j).2.2 m
  spare _ := Recipes.Primary.measurable_vertex (measurable_spareRoad I o) measurable_const
  incoming_occurrence j := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).1
  incoming_length j := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).2.1
  incoming_vertex j m := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).2.2.1 m
  outgoing_occurrence j := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).2.2.2.1
  outgoing_length j := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).2.2.2.2.1
  outgoing_vertex j m := (transitionPieces_measurable hPF hp hMoment hμ hI7 I o j).2.2.2.2.2 m

/-! ### Measurability of the aligned output record -/

section Carrier

variable (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2)
  (hS : Recipes.Output.PiecesMeasurable fun ω => Closure.Output.pieces hPF hp hMoment hμ I o ω)
  (hF : ∀ j, Measurable fun ω =>
    Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω j)
include hS hF

theorem measurable_alignedChain_vertex (q : ℤ) :
    Measurable fun ω => (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex q :=
  Recipes.Output.measurable_chain_vertex hS hF (Recipes.Output.clusterGap_ge R)
    Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
    (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R)
    (fun ω => Closure.Output.primaryVertex_injective I o ω) q

theorem measurable_alignedChain_blockStart (k : ℤ) :
    Measurable fun ω =>
      Roads.blockStart (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths k :=
  Recipes.Output.measurable_chain_blockStart hS hF (Recipes.Output.clusterGap_ge R)
    Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
    (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R)
    (fun ω => Closure.Output.primaryVertex_injective I o ω) k

theorem measurable_alignedBoundary (k : ℤ) :
    Measurable fun ω => (Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k :=
  Recipes.Output.measurable_partition_boundary hF hS.Um_meas hS.Up_meas
    (Recipes.Output.clusterGap_ge R) (Recipes.Output.clusterMargin_pos R).le
    (Recipes.Output.clusterLength_nonneg R) k

theorem measurable_alignedClock (u : ℝ) :
    Measurable fun ω =>
      (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock u :=
  Recipes.Output.measurable_chainClock_eval
    (x := fun ω => Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω))
    (A := fun ω => Closure.Output.chain hPF hp hMoment hμ R hR I M o ω)
    (P := fun ω => Closure.Output.partition hPF hp hMoment hμ R I M o ω)
    (fun z => (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane z) 0)
    (measurable_alignedChain_vertex hPF hp hMoment hμ I R hR M o hS hF) (fun _ _ => rfl)
    (measurable_alignedChain_blockStart hPF hp hMoment hμ I R hR M o hS hF)
    (Recipes.Output.measurable_chain_blockIndex hS hF (Recipes.Output.clusterGap_ge R)
      Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
      (Recipes.Output.clusterMargin_pos R).le
      (Recipes.Output.clusterLength_nonneg R)
      fun ω => Closure.Output.primaryVertex_injective I o ω)
    (measurable_alignedBoundary hPF hp hMoment hμ I R M o hS hF) _ _ u

theorem measurable_alignedOutput_of :
    Measurable fun ω => (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1 :=
  Recipes.Output.measurable_withClock
    (A := fun ω => Closure.Output.chain hPF hp hMoment hμ R hR I M o ω)
    (measurable_alignedChain_vertex hPF hp hMoment hμ I R hR M o hS hF)
    (fun ω => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock)
    (measurable_alignedClock hPF hp hMoment hμ I R hR M o hS hF)
    (fun ω => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_monotone)
    (fun ω => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.1)
    (fun ω => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.physicalClock_proper.2)

end Carrier

/-- **U8, proved from I7.** The aligned output is a measurable walk-valued function. -/
theorem alignedOutput_measurable (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S) (R : ℕ)
    (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    Measurable fun ω => (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1 :=
  measurable_alignedOutput_of hPF hp hMoment hμ I R hR M o
    (piecesMeasurable hPF hp hMoment hμ hI7 I o) (measurable_flags hPF hp hMoment hμ hI7 I M o)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
