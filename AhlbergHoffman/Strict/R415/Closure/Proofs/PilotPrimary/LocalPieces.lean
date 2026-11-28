/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.PrimaryPieces
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalTests
import Mathlib.Tactic

/-! # Measurability of the localized primary pieces

This is the proof for the aligned primary pieces (`Closure/Proofs/PilotOutput/PrimaryPieces.lean`)
with the localized output record: the crossing candidate attaches the localized selected link
(fibre-measurable, `fiberMeasurable_localSelectedLink`, from `LocalSelection`), and the tie rule
compares the two candidates' costs in the environment masked to the slot box (measurable,
`measurable_maskedEnvironment`). The baseline candidate, the attachment tests and the bounded
candidate are those of `PilotOutput`, used as they are (`PilotOutput.*`; its fibre calculus is
definitionally the one of `LocalFibers.lean`).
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

theorem fiberMeasurable_localCrossingPiece (I : Run P p S) (o : Fin 2) (i : ℤ) :
    PilotOutput.FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.localCrossingPiece hPF hp hMoment hμ I o i ω⟩ : SIPath)) := by
  have hR := PilotOutput.measurable_baselineRoad I o
  have hW (k : ℤ) := PilotOutput.measurable_wall I (Closure.Improvement.primaryKey o) k
  have hoff (k : ℤ) := PilotOutput.measurable_offsets I o k
  have hsel : PilotOutput.FiberMeasurable
      (fun ω => Closure.Output.localPrimaryRoute hPF hp hMoment hμ I o i ω) := fun q =>
    fiberMeasurable_localSelectedLink hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
      (Recipes.Primary.primaryRow I i) q
  refine hsel.select
    (g := fun q ω => (⟨_, _, Deterministic.Slots.totalPrimaryCrossing
      (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i q⟩ : SIPath))
    fun q => ?_
  rcases q with _ | ⟨⟨a, b⟩, P₀⟩
  · exact PilotOutput.fiberMeasurable_baselinePiece I o i
  · intro Q
    have he : {ω | (⟨_, _, Deterministic.Slots.totalPrimaryCrossing
        (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), P₀))⟩ : SIPath) = Q} =
        {ω | (if PilotOutput.CrossingOK (Closure.Improvement.baselineRoad I o ω)
            (Closure.Output.walls I o ω)
            (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
            (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀
          then PilotOutput.crossingData (Closure.Improvement.baselineRoad I o ω)
            (Closure.Output.walls I o ω)
            (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
            (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀
          else PilotOutput.forwardData (Closure.Improvement.baselineRoad I o ω)
            (Closure.Output.totalCut I o i ω) (Closure.Output.totalCut I o (i + 1) ω)) =
          PilotOutput.pathData Q} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [← PilotOutput.pathData_injective.eq_iff, PilotOutput.pathData_totalPrimaryCrossing]
      rfl
    rw [he]
    have hc (k : ℤ) : Measurable fun ω => (k : ℝ) * Recipes.Primary.slope I -
        Closure.Output.offsets I o ω k - Recipes.Primary.heightRadius I :=
      (measurable_const.sub (hoff k)).sub measurable_const
    have hd (k : ℤ) : Measurable fun ω => (k : ℝ) * Recipes.Primary.slope I -
        Closure.Output.offsets I o ω k + Recipes.Primary.heightRadius I :=
      (measurable_const.sub (hoff k)).add measurable_const
    have hm (k : ℤ) := Recipes.Primary.measurable_meetPair hR (hW k)
      (measurable_const (a := (k : ℝ) - Recipes.Primary.cutRadius I))
      (measurable_const (a := (k : ℝ) + Recipes.Primary.cutRadius I)) (hc k) (hd k)
    have hok : MeasurableSet {ω | PilotOutput.CrossingOK (Closure.Improvement.baselineRoad I o ω)
        (Closure.Output.walls I o ω) (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
        (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀} := by
      simp only [PilotOutput.CrossingOK, Set.ofPred_and]
      refine (PilotOutput.measurableSet_windowExists hR (hW i) _ _ (hc i) (hd i)).inter
        ((PilotOutput.measurableSet_windowExists hR (hW (i + 1)) _ _ (hc (i + 1))
          (hd (i + 1))).inter
          ((measurableSet_eq_fun measurable_const
            (Recipes.Primary.measurable_vertex (hW i) measurable_const)).inter
          ((measurableSet_eq_fun measurable_const
            (Recipes.Primary.measurable_vertex (hW (i + 1)) measurable_const)).inter
          ((PilotOutput.measurableSet_le_int (hm i).snd measurable_const).inter
            (PilotOutput.measurableSet_le_int measurable_const (hm (i + 1)).snd)))))
    have hX : PilotOutput.FiberMeasurable fun ω => PilotOutput.crossingData
        (Closure.Improvement.baselineRoad I o ω)
        (Closure.Output.walls I o ω) (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
        (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀ := by
      have h1 := PilotOutput.fiberMeasurable_forwardData (hW i) (hm i).snd
        (measurable_const (a := a))
      have h2 := PilotOutput.fiberMeasurable_forwardData (hW (i + 1)) (measurable_const (a := b))
        (hm (i + 1)).snd
      exact (PilotOutput.FiberMeasurable.of_measurable
        (PilotOutput.measurable_cutVertex I o i)).prodMk
        ((PilotOutput.FiberMeasurable.of_measurable
          (PilotOutput.measurable_cutVertex I o (i + 1))).prodMk
          ((h1.prodMk h2).comp fun x => (x.1.2.2 ++ P₀.walk.support.tail) ++ x.2.2.2.tail))
    exact (PilotOutput.FiberMeasurable.ite hok hX
      (PilotOutput.fiberMeasurable_forwardData hR (PilotOutput.measurable_totalCut I o i)
        (PilotOutput.measurable_totalCut I o (i + 1)))) _

theorem fiberMeasurable_localSelectedPrimary (I : Run P p S) (o : Fin 2) (i : ℤ) :
    PilotOutput.FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.localSelectedPrimary hPF hp hMoment hμ I o i ω⟩ : SIPath)) := by
  have he := measurable_maskedEnvironment I (Closure.Improvement.primaryKey o)
    (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i)
  have hcost {f : I.Ω → SIPath} (hf : PilotOutput.FiberMeasurable f) :
      Measurable fun ω => Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I
        (Closure.Improvement.primaryKey o)
        (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω)
        (f ω).walk.support :=
    hf.measurable_select (g := fun P ω => Recipes.Primary.listCost
      (Closure.Improvement.maskedEnvironment I (Closure.Improvement.primaryKey o)
        (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω) P.walk.support)
      fun P => Recipes.Primary.measurable_listCost he _
  have hB := hcost (PilotOutput.fiberMeasurable_baselinePiece I o i)
  have hL := hcost (fiberMeasurable_localCrossingPiece hPF hp hMoment hμ I o i)
  have hfun : (fun ω => (⟨_, _, Closure.Output.localSelectedPrimary hPF hp hMoment hμ I o i ω⟩ :
      SIPath)) = fun ω => if Recipes.Primary.listCost
          (Closure.Improvement.maskedEnvironment I (Closure.Improvement.primaryKey o)
            (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω)
          (Closure.Output.baselinePiece I o i ω).support ≤
        Recipes.Primary.listCost (Closure.Improvement.maskedEnvironment I
            (Closure.Improvement.primaryKey o)
            (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω)
          (Closure.Output.localCrossingPiece hPF hp hMoment hμ I o i ω).support
      then (⟨_, _, Closure.Output.baselinePiece I o i ω⟩ : SIPath)
      else ⟨_, _, Closure.Output.localCrossingPiece hPF hp hMoment hμ I o i ω⟩ := by
    funext ω
    unfold Closure.Output.localSelectedPrimary Deterministic.Slots.selectPrimary
    rw [Recipes.Primary.walkCost_eq_listCost, Recipes.Primary.walkCost_eq_listCost]
    split_ifs <;> rfl
  rw [hfun]
  exact PilotOutput.FiberMeasurable.ite (measurableSet_le hB hL)
    (PilotOutput.fiberMeasurable_baselinePiece I o i)
    (fiberMeasurable_localCrossingPiece hPF hp hMoment hμ I o i)

theorem fiberMeasurable_localPrimaryPath (I : Run P p S) (o : Fin 2) (i : ℤ) :
    PilotOutput.FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.localPrimaryPath hPF hp hMoment hμ I o i ω⟩ : SIPath)) :=
  ((PilotOutput.FiberMeasurable.of_measurable (PilotOutput.measurable_cutVertex I o i)).prodMk
    ((PilotOutput.FiberMeasurable.of_measurable
      (PilotOutput.measurable_cutVertex I o (i + 1))).prodMk
      (fiberMeasurable_localSelectedPrimary hPF hp hMoment hμ I o i))).comp
    (PilotOutput.boundedPrimary I o i)

/-- **U5.** The bounded primary vertices and the localized primary walks are measurable. -/
theorem localPrimaryPieces_measurable (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => (Closure.Output.localPieces hPF hp hMoment hμ I o ω).vertex j) ∧
      Measurable (fun ω =>
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).primary j).length) ∧
      ∀ m : ℕ, Measurable (fun ω =>
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).primary j).getVert m) :=
  ⟨PilotOutput.measurable_primaryVertex I o j,
    ((fiberMeasurable_localPrimaryPath hPF hp hMoment hμ I o j).comp
      fun P => P.walk.length).measurable,
    fun m => ((fiberMeasurable_localPrimaryPath hPF hp hMoment hμ I o j).comp
      fun P => P.walk.getVert m).measurable⟩

/-! ### The localized transition records (U7) -/

theorem localIncomingArrival_get (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (h : (Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).isSome) :
    ((Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).get h).occurrence =
        ((Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω).map Prod.fst).getD 0 ∧
      ((Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).get h).path.length =
        ((Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω).map
          fun q => q.2.walk.length).getD 0 ∧
      ∀ m, ((Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).get h).path.getVert m =
        ((Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω).map
          fun q => q.2.walk.getVert m).getD 0 := by
  obtain ⟨q, hq, hok⟩ := (localIncomingArrival_isSome_iff hPF hp hMoment hμ I o k ω).mp h
  rw [Option.get_of_eq_some h (localIncomingArrival_eq hPF hp hMoment hμ I o k ω hq hok), hq]
  simp only [Option.map_some, Option.getD_some, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_copy, implies_true, and_self]

theorem localOutgoingDeparture_get (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (h : (Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).isSome) :
    ((Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).get h).occurrence =
        ((Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map Prod.fst).getD 0 ∧
      ((Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).get h).suffix.length =
        ((Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map
          fun q => q.2.walk.length).getD 0 ∧
      ∀ m, ((Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).get h).suffix.getVert
          m =
        ((Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map
          fun q => q.2.walk.getVert m).getD 0 := by
  obtain ⟨q, hq, hok⟩ := (localOutgoingDeparture_isSome_iff hPF hp hMoment hμ I o j ω).mp h
  rw [Option.get_of_eq_some h (localOutgoingDeparture_eq hPF hp hMoment hμ I o j ω hq hok), hq]
  simp only [Option.map_some, Option.getD_some, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_copy, implies_true, and_self]

/-- **U7.** The localized transition records, with defaults off their tests, are measurable. -/
theorem localTransitionPieces_measurable (I : Run P p S) (o : Fin 2) (j : ℤ) :
    (Measurable fun ω => if h : Closure.Output.localIncomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).occurrence else 0) ∧
    (Measurable fun ω => if h : Closure.Output.localIncomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).path.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω =>
      if h : Closure.Output.localIncomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).incoming j h).path.getVert m
      else 0) ∧
    (Measurable fun ω => if h : Closure.Output.localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence else 0) ∧
    (Measurable fun ω => if h : Closure.Output.localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω =>
      if h : Closure.Output.localOutgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.localPieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.getVert m
      else 0) := by
  have hm := measurableSet_setOfPred.mpr (localTests_measurable hPF hp hMoment hμ I o j).1
  have hp' := measurableSet_setOfPred.mpr (localTests_measurable hPF hp hMoment hμ I o j).2
  have hi := fiberMeasurable_localIncomingRoute hPF hp hMoment hμ I o j
  have ho := fiberMeasurable_localOutgoingRoute hPF hp hMoment hμ I o j
  refine ⟨?_, ?_, fun m => ?_, ?_, ?_, fun m => ?_⟩
  · exact PilotOutput.measurable_dite_obs hm
      ((hi.comp fun x => (x.map Prod.fst).getD 0).measurable)
      (fun ω h => (localIncomingArrival_get hPF hp hMoment hμ I o j ω h.2).1) 0
  · exact PilotOutput.measurable_dite_obs hm
      ((hi.comp fun x => (x.map fun q => q.2.walk.length).getD 0).measurable)
      (fun ω h => (localIncomingArrival_get hPF hp hMoment hμ I o j ω h.2).2.1) 0
  · exact PilotOutput.measurable_dite_obs hm
      ((hi.comp fun x => (x.map fun q => q.2.walk.getVert m).getD 0).measurable)
      (fun ω h => (localIncomingArrival_get hPF hp hMoment hμ I o j ω h.2).2.2 m) 0
  · exact PilotOutput.measurable_dite_obs hp'
      ((ho.comp fun x => (x.map Prod.fst).getD 0).measurable)
      (fun ω h => (localOutgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).1) 0
  · exact PilotOutput.measurable_dite_obs hp'
      ((ho.comp fun x => (x.map fun q => q.2.walk.length).getD 0).measurable)
      (fun ω h => (localOutgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).2.1) 0
  · exact PilotOutput.measurable_dite_obs hp'
      ((ho.comp fun x => (x.map fun q => q.2.walk.getVert m).getD 0).measurable)
      (fun ω h => (localOutgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).2.2 m) 0

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
