/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.ShiftPairing

/-!
# Preservation of the crossing measure for measurable vertex functions

Finite edge partitions reduce preservation to the
skew translations of the environment and the level.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

variable {A : Config → Vertex → ℝ}

def crossingPull (A : Config → Vertex → ℝ) (i : Fin 4) (E : Set State) : Set (Config × ℝ) :=
  {p | IsCrossing A (referenceState i p) ∧ referenceState i p ∈ E}

def successorPiece (A : Config → Vertex → ℝ) (i j : Fin 4) : Set (Config × ℝ) :=
  {p | IsCrossing A (referenceState i p) ∧ (succData (A p.1) p.2 (0, i)).2 = j}

def predecessorPiece (A : Config → Vertex → ℝ) (i j : Fin 4) : Set (Config × ℝ) :=
  {p | IsCrossing A (referenceState j p) ∧ (predData (A p.1) p.2 (0, j)).2 = i}

theorem measurableSet_reference_crossing (hA : ∀ x, Measurable (fun ω => A ω x)) (i : Fin 4) :
    MeasurableSet {p : Config × ℝ | IsCrossing A (referenceState i p)} := by
  have hreg : {p : Config × ℝ | p.2 ∉ range (A p.1)} =
      ⋂ x : Vertex, {p | A p.1 x ≠ p.2} := by ext p; simp
  change MeasurableSet ({p : Config × ℝ | p.2 ∉ range (A p.1)} ∩
    ({p | p.2 < A p.1 (corner 0 i)} ∩ {p | A p.1 (corner 0 (i + 1)) < p.2}))
  rw [hreg]
  exact (MeasurableSet.iInter fun x =>
    (measurableSet_eq_fun ((hA x).comp measurable_fst) measurable_snd).compl).inter
      ((measurableSet_lt measurable_snd ((hA _).comp measurable_fst)).inter
        (measurableSet_lt ((hA _).comp measurable_fst) measurable_snd))

theorem measurableSet_crossingPull (hA : ∀ x, Measurable (fun ω => A ω x))
    (i : Fin 4) {E : Set State} (hE : MeasurableSet E) : MeasurableSet (crossingPull A i E) :=
  (measurableSet_reference_crossing hA i).inter ((measurable_referenceState i) hE)

theorem measurable_reference_data (hA : ∀ x, Measurable (fun ω => A ω x)) (i : Fin 4) :
    Measurable (fun p : Config × ℝ => (succData (A p.1) p.2 (0, i)).2) ∧
    Measurable (fun p : Config × ℝ => (predData (A p.1) p.2 (0, i)).2) := by
  have hp : Measurable (fun p : Config × ℝ => (p, ((0 : Vertex), i))) :=
    measurable_id.prodMk measurable_const
  exact ⟨((measurable_crossing_data hA).1.comp hp).snd,
    ((measurable_crossing_data hA).2.comp hp).snd⟩

theorem measurableSet_successorPiece (hA : ∀ x, Measurable (fun ω => A ω x)) (i j : Fin 4) :
    MeasurableSet (successorPiece A i j) :=
  (measurableSet_reference_crossing hA i).inter
    ((measurable_reference_data hA i).1 (measurableSet_singleton j))

theorem measurableSet_predecessorPiece (hA : ∀ x, Measurable (fun ω => A ω x)) (i j : Fin 4) :
    MeasurableSet (predecessorPiece A i j) :=
  (measurableSet_reference_crossing hA j).inter
    ((measurable_reference_data hA j).2 (measurableSet_singleton i))

theorem crossMeasure_apply_reference {P : Measure Config} {E : Set State} (hE : MeasurableSet E) :
    crossMeasure A P E = ∑ i : Fin 4, (P.prod volume) (crossingPull A i E) := by
  rw [crossMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hE, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  change (((P.prod volume).restrict {p | IsCrossing A (referenceState i p)}).map (referenceState i)) E = _
  rw [Measure.map_apply (measurable_referenceState i) hE,
    Measure.restrict_apply ((measurable_referenceState i) hE)]
  congr 1
  ext p
  exact and_comm

theorem sum_predecessorPiece {P : Measure Config} (hA : ∀ x, Measurable (fun ω => A ω x))
    {E : Set State} (hE : MeasurableSet E) (j : Fin 4) :
    ∑ i : Fin 4, (P.prod volume) (predecessorPiece A i j ∩ crossingPull A j E) =
      (P.prod volume) (crossingPull A j E) := by
  have hu : (⋃ i : Fin 4, predecessorPiece A i j ∩ crossingPull A j E) = crossingPull A j E := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact hi.2
    · intro hp
      exact mem_iUnion.mpr ⟨(predData (A p.1) p.2 (0, j)).2, ⟨⟨hp.1, rfl⟩, hp⟩⟩
  have hd : Pairwise (Function.onFun Disjoint fun i : Fin 4 =>
      predecessorPiece A i j ∩ crossingPull A j E) := by
    intro i k hik
    rw [Function.onFun, disjoint_left]
    rintro p ⟨⟨_, hi⟩, _⟩ ⟨⟨_, hk⟩, _⟩
    exact hik (hi.symm.trans hk)
  conv_rhs => rw [← hu]
  rw [measure_iUnion hd (fun i =>
    (measurableSet_predecessorPiece hA i j).inter (measurableSet_crossingPull hA j hE)), tsum_fintype]

theorem map_crossBack_eq_measurable {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hA : ∀ x, Measurable (fun ω => A ω x))
    (hc : ∀ᵐ ω ∂P, ∀ z x, A (latticeShift z ω) x = A ω (x + z) - A ω z) :
    (crossMeasure A P).map (crossBack A) = crossMeasure A P := by
  have hm := (measurable_crossing_shifts hA).2
  have hcov : ∀ᵐ p : Config × ℝ ∂(P.prod volume), ∀ z x,
      A (latticeShift z p.1) x = A p.1 (x + z) - A p.1 z :=
    Measure.quasiMeasurePreserving_fst.ae hc
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hm hE, crossMeasure_apply_reference (hm hE), crossMeasure_apply_reference hE]
  have hp (i : Fin 4) : (P.prod volume) (crossingPull A i (crossBack A ⁻¹' E)) =
      ∑ j : Fin 4, (P.prod volume) (predecessorPiece A i j ∩ crossingPull A j E) := by
    have hu : crossingPull A i (crossBack A ⁻¹' E) =ᵐ[P.prod volume]
        ⋃ j : Fin 4, successorPiece A i j ∩ levelShift A (step i) ⁻¹' crossingPull A j E := by
      apply Filter.eventuallyEqSet_iff.mpr
      filter_upwards [hcov] with p hcω
      have he (j : Fin 4) (hj : (succData (A p.1) p.2 (0, i)).2 = j) :
          crossBack A (referenceState i p) = referenceState j (levelShift A (step i) p) := by
        simp only [crossBack, crossPrev, moveBack, referenceState, levelShift, succData, zero_add]
        exact congrArg (fun k => (⟨latticeShift (step i) p.1, p.2 - A p.1 (step i), 0, k⟩ : State)) hj
      constructor
      · rintro ⟨hcross, hmem⟩
        let j := (succData (A p.1) p.2 (0, i)).2
        have hpair := (reference_pairing hcω i j).mp ⟨hcross, rfl⟩
        exact mem_iUnion.mpr ⟨j, ⟨⟨hcross, rfl⟩, ⟨hpair.1, (he j rfl) ▸ hmem⟩⟩⟩
      · intro hp
        obtain ⟨j, ⟨hcross, hj⟩, htarget⟩ := mem_iUnion.mp hp
        refine ⟨hcross, ?_⟩
        change crossBack A (referenceState i p) ∈ E
        rw [he j hj]
        exact htarget.2
    rw [measure_congr hu]
    have hd : Pairwise (Function.onFun Disjoint fun j : Fin 4 =>
        successorPiece A i j ∩ levelShift A (step i) ⁻¹' crossingPull A j E) := by
      intro j k hjk
      rw [Function.onFun, disjoint_left]
      rintro p ⟨⟨_, hj⟩, _⟩ ⟨⟨_, hk⟩, _⟩
      exact hjk (hj.symm.trans hk)
    rw [measure_iUnion hd (fun j => (measurableSet_successorPiece hA i j).inter
      ((measurable_levelShift hA (step i)) (measurableSet_crossingPull hA j hE))), tsum_fintype]
    apply Finset.sum_congr rfl
    intro j hj
    have he : successorPiece A i j ∩ levelShift A (step i) ⁻¹' crossingPull A j E =ᵐ[P.prod volume]
        levelShift A (step i) ⁻¹' (predecessorPiece A i j ∩ crossingPull A j E) := by
      apply Filter.eventuallyEqSet_iff.mpr
      filter_upwards [hcov] with p hcω
      exact and_congr_left fun _ => reference_pairing hcω i j
    rw [measure_congr he]
    exact (measurePreserving_levelShift hP hA (step i)).measure_preimage
      ((measurableSet_predecessorPiece hA i j).inter
        (measurableSet_crossingPull hA j hE)).nullMeasurableSet
  simp only [hp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_predecessorPiece hA hE j

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
