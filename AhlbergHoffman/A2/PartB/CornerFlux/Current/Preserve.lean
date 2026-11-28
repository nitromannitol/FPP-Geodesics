/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Cover

/-!
# The translated successor preserves the current
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

section Sets

variable (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
  (hL : Measurable L)
include hd hL

omit hL in
theorem measurable_succIdx (i : Fin 4) : Measurable (succIdx B i) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile B p.1 p.2 x) := fun x => hd 0 x
  have hu : Measurable (fun c : Coord =>
      succData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := measurable_succTuple hB
  have hc : Measurable (fun p : LevelBase => ((p.1, p.2.1, p.2.2, 0, i) : Coord)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_const.prodMk measurable_const)))
  exact ((measurable_snd.comp hu).comp hc :)

omit hL in
theorem measurable_predIdx (j : Fin 4) :
    Measurable (fun p : LevelBase => (predData (Profile B p.1 p.2.1) p.2.2 (0, j)).2) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile B p.1 p.2 x) := fun x => hd 0 x
  have hu : Measurable (fun c : Coord =>
      predData (Profile B c.1 c.2.1) c.2.2.1 (c.2.2.2.1, c.2.2.2.2)) := measurable_predTuple hB
  have hc : Measurable (fun p : LevelBase => ((p.1, p.2.1, p.2.2, 0, j) : Coord)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_const.prodMk measurable_const)))
  have h1 : Measurable (fun p : LevelBase => predData (Profile B p.1 p.2.1) p.2.2 (0, j)) :=
    hu.comp hc
  exact measurable_snd.comp h1

theorem measurableSet_edgeSet (i j : Fin 4) : MeasurableSet (EdgeSet L B i j) :=
  (measurableSet_outSet hd hL i).inter ((measurable_succIdx hd i) (measurableSet_singleton j))

theorem measurableSet_predSet (i j : Fin 4) : MeasurableSet (PredSet L B i j) :=
  (measurableSet_outSet hd hL j).inter ((measurable_predIdx hd j) (measurableSet_singleton i))

end Sets

theorem sum_predSet_eq (P : Measure Config)
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) {A : Set (CrossingState L B)} (hA : MeasurableSet A) (j : Fin 4) :
    ∑ i : Fin 4, levelMeasure P L (PredSet L B i j ∩ pull j A) = levelMeasure P L (pull j A) := by
  have hm : ∀ i, MeasurableSet (PredSet L B i j ∩ pull j A) := fun i =>
    (measurableSet_predSet hd hL i j).inter (measurableSet_pull hd hL j hA)
  have hU : (⋃ i : Fin 4, PredSet L B i j ∩ pull j A) = pull j A := by
    ext p
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, _, h⟩; exact h
    · intro h
      exact ⟨(predData (Profile B p.1 p.2.1) p.2.2 (0, j)).2, ⟨pull_subset j A h, rfl⟩, h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin 4 => PredSet L B i j ∩ pull j A) := by
    intro i i' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
    exact hne (h1.symm.trans h2)
  conv_rhs => rw [← hU]
  rw [measure_iUnion hdisj hm, tsum_fintype]

/-- The translated successor preserves the current. -/
theorem measurePreserving_translatedSuccessor (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    MeasurePreserving (translatedSuccessor L B) (currentMeasure P L B) (currentMeasure P L B) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hSm := measurable_translatedSuccessor hd hL
  refine ⟨hSm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hSm hA, currentMeasure_apply P hd hL (hSm hA),
    currentMeasure_apply P hd hL hA]
  have hae : ∀ᵐ p ∂levelMeasure P L, ∀ i, TransAt L B (step i) p.1 p.2.1 :=
    ae_all_iff.2 fun i => ae_levelMeasure_transAt P hP hfam hpath (step i)
  have hw : ∀ᵐ p ∂levelMeasure P L, p ∈ levelWindow L :=
    ae_restrict_mem (Marked.measurableSet_levelWindow hL)
  have hTm : ∀ i, Measurable (markedShift L B (step i)) := fun i =>
    Marked.measurable_markedShift hd L _
  have h1 : ∀ i, pull i (translatedSuccessor L B ⁻¹' A) =ᵐ[levelMeasure P L]
      ⋃ j, (EdgeSet L B i j ∩ markedShift L B (step i) ⁻¹' pull j A) := by
    intro i
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hae] with p hp
    constructor
    · intro h
      obtain ⟨hpO, hS⟩ := mem_pull.1 h
      obtain ⟨hm, heq⟩ := translatedSuccessor_stateOf (p := ⟨p, hpO⟩) (hp i)
      refine mem_iUnion.2 ⟨succIdx B i p, ⟨hpO, rfl⟩, mem_pull.2 ⟨hm, ?_⟩⟩
      have hS' : translatedSuccessor L B (stateOf i ⟨p, hpO⟩) ∈ A := hS
      rwa [heq] at hS'
    · intro h
      obtain ⟨j, ⟨hpO, hj⟩, hT⟩ := mem_iUnion.1 h
      subst hj
      obtain ⟨hm', hA'⟩ := mem_pull.1 hT
      obtain ⟨hm, heq⟩ := translatedSuccessor_stateOf (p := ⟨p, hpO⟩) (hp i)
      refine mem_pull.2 ⟨hpO, ?_⟩
      show translatedSuccessor L B (stateOf i ⟨p, hpO⟩) ∈ A
      rw [heq]
      exact hA'
  have h2 : ∀ i, levelMeasure P L (pull i (translatedSuccessor L B ⁻¹' A)) =
      ∑ j : Fin 4, levelMeasure P L (PredSet L B i j ∩ pull j A) := by
    intro i
    rw [measure_congr (h1 i)]
    have hm : ∀ j, MeasurableSet (EdgeSet L B i j ∩ markedShift L B (step i) ⁻¹' pull j A) :=
      fun j => (measurableSet_edgeSet hd hL i j).inter (hTm i (measurableSet_pull hd hL j hA))
    have hdisj : Pairwise (Function.onFun Disjoint
        fun j : Fin 4 => EdgeSet L B i j ∩ markedShift L B (step i) ⁻¹' pull j A) := by
      intro j j' hne
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hne (h1.symm.trans h2)
    rw [measure_iUnion hdisj hm, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : EdgeSet L B i j ∩ markedShift L B (step i) ⁻¹' pull j A =ᵐ[levelMeasure P L]
        markedShift L B (step i) ⁻¹' (PredSet L B i j ∩ pull j A) := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hae, hw] with p hp hwp
      constructor
      · rintro ⟨⟨hpO, hj⟩, hT⟩
        refine ⟨?_, hT⟩
        have := markedShift_mem_predSet hpO (hp i)
        rwa [hj] at this
      · rintro ⟨hF, hT⟩
        exact ⟨mem_edgeSet_of_markedShift hwp (hp i) hF, hT⟩
    rw [measure_congr he]
    exact (hshift (step i)).measure_preimage
      (((measurableSet_predSet hd hL i j).inter (measurableSet_pull hd hL j hA)).nullMeasurableSet)
  simp only [h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_predSet_eq P hd hL hA j

end AhlbergHoffman.A2.PartB.CornerFlux
