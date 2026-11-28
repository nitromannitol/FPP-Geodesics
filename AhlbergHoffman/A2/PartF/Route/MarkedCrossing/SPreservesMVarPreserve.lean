/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarLift

/-! # The finite partition of outgoing marked occurrences -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- The unmarked level coordinates on a marked slice. -/
def markedLevelBase (p : MarkedLevel) : LevelBase := (p.1, p.2.2.1, p.2.2.2)

/-- Outgoing occurrences classified by their successor edge. -/
def markedLevelEdge (D : MarkedVarData) (W : Set (Config × Slope × ℝ)) (i j : Fin 4) : Set MarkedLevel :=
  {p | p ∈ markedLevelOut D W i ∧ succIdx (D.bAt p.2.1) i (markedLevelBase p) = j}

/-- Outgoing occurrences classified by their predecessor edge. -/
def markedLevelPred (D : MarkedVarData) (W : Set (Config × Slope × ℝ)) (i j : Fin 4) : Set MarkedLevel :=
  {p | p ∈ markedLevelOut D W j ∧
    (predData (Profile (D.bAt p.2.1) p.1 p.2.2.1) p.2.2.2 (0, j)).2 = i}

/-- The edge and predecessor partitions are Borel on the joint parameter window. -/
theorem measurableSet_markedLevel_partitions {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hW : MeasurableSet W)
    (hprof : ∀ x : Vertex, Measurable (fun q : W => Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 x))
    (i j : Fin 4) : MeasurableSet (markedLevelEdge D W i j) ∧ MeasurableSet (markedLevelPred D W i j) := by
  have hm := measurableSet_markedLevelOut hW hprof
  have hidx (k : Fin 4) :
      Measurable (fun p : markedLevelOut D W k =>
        (predData (Profile (D.bAt p.1.2.1) p.1.1 p.1.2.2.1) p.1.2.2.2 (0, k)).2) ∧
      Measurable (fun p : markedLevelOut D W k => succIdx (D.bAt p.1.2.1) k (markedLevelBase p)) := by
    let a : markedLevelOut D W k → W := fun p => ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2.1⟩
    have ham : Measurable a := (show Measurable (fun p : markedLevelOut D W k =>
      (p.1.1, p.1.2.1, p.1.2.2.1)) by fun_prop).subtype_mk
    have hd := measurable_profile_crossing_data
      (fun p : markedLevelOut D W k => Profile (D.bAt p.1.2.1) p.1.1 p.1.2.2.1)
      (fun p => p.1.2.2.2) (fun _ => ((0 : Vertex), k))
      (fun x => (hprof x).comp ham) (by fun_prop) measurable_const
    exact ⟨hd.1.snd, hd.2.snd⟩
  constructor
  · have h := (MeasurableEmbedding.subtype_coe (hm i)).measurableSet_image.mpr
      ((hidx i).2 (measurableSet_singleton j))
    convert h using 1
    ext p
    simp only [markedLevelEdge, mem_ofPred_eq, mem_image, mem_preimage, mem_singleton_iff]
    exact ⟨fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩, fun ⟨q, hq, heq⟩ => by subst p; exact ⟨q.2, hq⟩⟩
  · have h := (MeasurableEmbedding.subtype_coe (hm j)).measurableSet_image.mpr
      ((hidx j).1 (measurableSet_singleton i))
    convert h using 1
    ext p
    simp only [markedLevelPred, mem_ofPred_eq, mem_image, mem_preimage, mem_singleton_iff]
    exact ⟨fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩, fun ⟨q, hq, heq⟩ => by subst p; exact ⟨q.2, hq⟩⟩

/-- On its window a marked outgoing occurrence is exactly the ordinary slice occurrence. -/
theorem markedLevelOut_iff_slice {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (p : MarkedLevel) (i : Fin 4) :
    p ∈ markedLevelOut D W i ↔ (p.1, p.2.1, p.2.2.1) ∈ W ∧
      markedLevelBase p ∈ OutSet (D.lAt p.2.1) (D.bAt p.2.1) i := by
  exact ⟨fun h => ⟨h.1, hw _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The slice successor formula with the slope mark retained. -/
theorem markedLevelBack_state {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) {i : Fin 4}
    (p : markedLevelOut D W i)
    (hT : Cur.TransAt (D.lAt p.1.2.1) (D.bAt p.1.2.1) (step i) p.1.1 p.1.2.2.1)
    (hW' : ((markedLevelShift D (step i) p).1, (markedLevelShift D (step i) p).2.1,
      (markedLevelShift D (step i) p).2.2.1) ∈ W) :
    ∃ hp : markedLevelShift D (step i) p ∈ markedLevelOut D W
      (succIdx (D.bAt p.1.2.1) i (markedLevelBase p)),
      markedBack D (markedLevelState hw i p) = markedLevelState hw _ ⟨markedLevelShift D (step i) p, hp⟩ := by
  have ho := ((markedLevelOut_iff_slice hw p i).mp p.2).2
  obtain ⟨hm, heq⟩ := translatedSuccessor_stateOf (p := ⟨markedLevelBase p, ho⟩) hT
  refine ⟨⟨hW', hm.2⟩, ?_⟩
  exact congrArg (MarkedState.mk p.1.2.1) heq

/-- A measurable version of the translated successor preserves the lifted current. -/
theorem markedLevelCurrent_map_back {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1))
    (hm : ∀ i, MeasurableSet (markedLevelOut D W i))
    (hparts : ∀ i j, MeasurableSet (markedLevelEdge D W i j) ∧ MeasurableSet (markedLevelPred D W i j))
    (ν : Measure MarkedLevel)
    (hΦ : ∀ i : Fin 4, AEMeasurable (markedLevelShift D (step i)) ν ∧
      ν.map (markedLevelShift D (step i)) = ν)
    (T : MarkedState D → MarkedState D) (hTm : Measurable T)
    (hfull : ∀ᵐ p ∂ν, (p.1, p.2.1, p.2.2.1) ∈ W ∧
      ∀ i : Fin 4,
        Cur.TransAt (D.lAt p.2.1) (D.bAt p.2.1) (step i) p.1 p.2.2.1 ∧
        ((markedLevelShift D (step i) p).1, (markedLevelShift D (step i) p).2.1,
          (markedLevelShift D (step i) p).2.2.1) ∈ W ∧
        ∀ hp : p ∈ markedLevelOut D W i,
          T (markedLevelState hw i ⟨p, hp⟩) = markedBack D (markedLevelState hw i ⟨p, hp⟩)) :
    (markedLevelCurrent hw ν).map T = markedLevelCurrent hw ν := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hTm hA, markedLevelCurrent_apply hw ν hm (hTm hA),
    markedLevelCurrent_apply hw ν hm hA]
  have hp i := measurableSet_markedLevelPull hw i (hm i) hA
  have h1 (i : Fin 4) : markedLevelPull hw i (T ⁻¹' A) =ᵐ[ν]
      ⋃ j : Fin 4, markedLevelEdge D W i j ∩
        markedLevelShift D (step i) ⁻¹' markedLevelPull hw j A := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hfull] with p hgood
    obtain ⟨hT, hW', hsame⟩ := hgood.2 i
    constructor
    · intro h
      obtain ⟨ho, ha⟩ := (mem_markedLevelPull hw i (T ⁻¹' A) p).mp h
      obtain ⟨ho', heq⟩ := markedLevelBack_state hw ⟨p, ho⟩ hT hW'
      refine mem_iUnion.mpr ⟨succIdx (D.bAt p.2.1) i (markedLevelBase p), ⟨ho, rfl⟩, ?_⟩
      apply (mem_markedLevelPull hw _ A _).mpr
      refine ⟨ho', ?_⟩
      change T (markedLevelState hw i ⟨p, ho⟩) ∈ A at ha
      rwa [hsame ho, heq] at ha
    · intro h
      obtain ⟨j, ⟨ho, hj⟩, ha⟩ := mem_iUnion.mp h
      subst j
      obtain ⟨ho', heq⟩ := markedLevelBack_state hw ⟨p, ho⟩ hT hW'
      obtain ⟨ho'', ha⟩ := (mem_markedLevelPull hw _ A _).mp ha
      apply (mem_markedLevelPull hw i (T ⁻¹' A) p).mpr
      refine ⟨ho, ?_⟩
      change T (markedLevelState hw i ⟨p, ho⟩) ∈ A
      rw [hsame ho, heq]
      exact ha
  have h2 (i j : Fin 4) : markedLevelEdge D W i j ∩
      markedLevelShift D (step i) ⁻¹' markedLevelPull hw j A =ᵐ[ν]
      markedLevelShift D (step i) ⁻¹' (markedLevelPred D W i j ∩ markedLevelPull hw j A) := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hfull] with p hgood
    obtain ⟨hT, hW', _⟩ := hgood.2 i
    constructor
    · rintro ⟨⟨ho, hj⟩, ha⟩
      have hpred := markedShift_mem_predSet (L := D.lAt p.2.1) (B := D.bAt p.2.1)
        (p := markedLevelBase p) (i := i) ((markedLevelOut_iff_slice hw p i).mp ho).2 hT
      change markedShift (D.lAt p.2.1) (D.bAt p.2.1) (step i) (markedLevelBase p) ∈
        PredSet (D.lAt p.2.1) (D.bAt p.2.1) i
          (succIdx (D.bAt p.2.1) i (markedLevelBase p)) at hpred
      rw [hj] at hpred
      exact ⟨⟨⟨hW', hpred.1.2⟩, hpred.2⟩, ha⟩
    · rintro ⟨⟨ho, hpred⟩, ha⟩
      have ho' := ((markedLevelOut_iff_slice hw _ j).mp ho).2
      have hpred' : markedShift (D.lAt p.2.1) (D.bAt p.2.1) (step i) (markedLevelBase p) ∈
          PredSet (D.lAt p.2.1) (D.bAt p.2.1) i j := ⟨ho', hpred⟩
      have hedge := mem_edgeSet_of_markedShift (L := D.lAt p.2.1) (B := D.bAt p.2.1)
        (p := markedLevelBase p) (i := i) (j := j) (hw _ hgood.1) hT hpred'

      exact ⟨⟨⟨hgood.1, hedge.1.2⟩, hedge.2⟩, ha⟩
  have hi (i : Fin 4) : ν (markedLevelPull hw i (T ⁻¹' A)) =
      ∑ j : Fin 4, ν (markedLevelPred D W i j ∩ markedLevelPull hw j A) := by
    rw [measure_congr (h1 i)]
    have hmeas (j : Fin 4) : NullMeasurableSet (markedLevelEdge D W i j ∩
        markedLevelShift D (step i) ⁻¹' markedLevelPull hw j A) ν :=
      (hparts i j).1.nullMeasurableSet.inter ((hΦ i).1.nullMeasurable (hp j))
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin 4 => markedLevelEdge D W i j ∩
        markedLevelShift D (step i) ⁻¹' markedLevelPull hw j A) := by
      intro j k hne
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨⟨_, hj⟩, _⟩ ⟨⟨_, hk⟩, _⟩
      exact hne (hj.symm.trans hk)
    rw [measure_iUnion₀ (fun j k hjk => (hdisj hjk).aedisjoint) hmeas, tsum_fintype]
    apply Finset.sum_congr rfl
    intro j hj
    rw [measure_congr (h2 i j),
      ← Measure.map_apply_of_aemeasurable (hΦ i).1 ((hparts i j).2.inter (hp j)), (hΦ i).2]
  simp only [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hU : (⋃ i : Fin 4, markedLevelPred D W i j ∩ markedLevelPull hw j A) = markedLevelPull hw j A := by
    ext p
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ha⟩
      exact ha
    · intro ha
      obtain ⟨ho, _⟩ := (mem_markedLevelPull hw j A p).mp ha
      exact mem_iUnion.mpr ⟨(predData (Profile (D.bAt p.2.1) p.1 p.2.2.1) p.2.2.2 (0, j)).2,
        ⟨ho, rfl⟩, ha⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin 4 => markedLevelPred D W i j ∩ markedLevelPull hw j A) := by
    intro i k hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨⟨_, hi⟩, _⟩ ⟨⟨_, hk⟩, _⟩
    exact hne (hi.symm.trans hk)
  have he := measure_iUnion hdisj (fun i => (hparts i j).2.inter (hp j)) (μ := ν)
  rw [tsum_fintype, hU] at he
  exact he.symm

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
