/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.RoundAe
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Preserve

/-!
# The translated successor and predecessor are inverse almost everywhere
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- A level point at which all translations behave: the translated profile law and the round trip
hold for every `z`, also at the translated point for `-z`. -/
def GoodPt (L : Config → ℝ) (B : Config → ℝ → Cocycle) (p : LevelBase) : Prop :=
  ∀ z : Vertex, TransAt L B z p.1 p.2.1 ∧ RoundAt L B z p.1 p.2.1 ∧
    TransAt L B (-z) (markedShift L B z p).1 (markedShift L B z p).2.1

theorem ae_goodPt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
    {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    ∀ᵐ p ∂levelMeasure P L, GoodPt L B p := by
  refine ae_all_iff.2 fun z => ?_
  have h1 := ae_levelMeasure_transAt P hP hfam hpath z
  have h2 := ae_levelMeasure_roundAt P hP hfam hpath z
  have h3 := (hshift z).quasiMeasurePreserving.ae (ae_levelMeasure_transAt P hP hfam hpath (-z))
  filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩

theorem predData_fst (f : Vertex → ℝ) (s : ℝ) (j : Fin 4) :
    (predData f s (0, j)).1 = step ((predData f s (0, j)).2 + 2) := by
  have h : predEdge f s 0 j + 2 + 2 = predEdge f s 0 j := add_two_add_two _
  simp only [predData, h, zero_add]

theorem translatedPredecessor_stateOf {j : Fin 4} {q : OutSet L B j}
    (h : TransAt L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1.1 q.1.2.1) :
    ∃ hm : markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1 ∈
        OutSet L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2,
      translatedPredecessor L B (stateOf j q) = stateOf
        (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2
        ⟨markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1, hm⟩ := by
  have hreg := q.2.2.1
  have hs := isOutgoing_predData hreg q.2.2.2
  have hm := markedShift_mem_outSet h hreg hs
  refine ⟨hm, coord_injective ?_⟩
  rw [coord_translatedPredecessor]
  simp only [predMap, shiftPair, shiftCoord, coord_stateOf, h, ite_true]
  rfl

theorem predecessor_successor_stateOf {i : Fin 4} {p : OutSet L B i} (hg : GoodPt L B p.1) :
    translatedPredecessor L B (translatedSuccessor L B (stateOf i p)) = stateOf i p := by
  obtain ⟨hT, hR, hT'⟩ := hg (step i)
  obtain ⟨hm, hS⟩ := translatedSuccessor_stateOf (p := p) hT
  have hF := markedShift_mem_predSet p.2 hT
  have h2 : (predData (Profile B (markedShift L B (step i) p.1).1 (markedShift L B (step i) p.1).2.1)
      (markedShift L B (step i) p.1).2.2 (0, succIdx B i p.1)).2 = i := hF.2
  have h1 := predData_fst (Profile B (markedShift L B (step i) p.1).1
      (markedShift L B (step i) p.1).2.1) (markedShift L B (step i) p.1).2.2 (succIdx B i p.1)
  rw [h2, step_add_two] at h1
  have hT'' : TransAt L B (predData (Profile B (markedShift L B (step i) p.1).1
      (markedShift L B (step i) p.1).2.1) (markedShift L B (step i) p.1).2.2
      (0, succIdx B i p.1)).1 (markedShift L B (step i) p.1).1
      (markedShift L B (step i) p.1).2.1 := by rw [h1]; exact hT'
  obtain ⟨hm2, hR'⟩ := translatedPredecessor_stateOf
    (q := ⟨markedShift L B (step i) p.1, hm⟩) hT''
  rw [hS, hR']
  have hrt := markedShift_neg_markedShift hT hR
  generalize (predData (Profile B (markedShift L B (step i) p.1).1
      (markedShift L B (step i) p.1).2.1) (markedShift L B (step i) p.1).2.2
      (0, succIdx B i p.1)).1 = z at h1 hm2
  generalize (predData (Profile B (markedShift L B (step i) p.1).1
      (markedShift L B (step i) p.1).2.1) (markedShift L B (step i) p.1).2.2
      (0, succIdx B i p.1)).2 = k at h2 hm2
  subst h1 h2
  exact coord_injective (congrArg (fun x : LevelBase => (x.1, x.2.1, x.2.2, (0 : Vertex), k)) hrt)

theorem successor_predecessor_stateOf {j : Fin 4} {q : OutSet L B j} (hg : GoodPt L B q.1) :
    translatedSuccessor L B (translatedPredecessor L B (stateOf j q)) = stateOf j q := by
  obtain ⟨hT, hR, hT'⟩ := hg (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1
  obtain ⟨hm, hRq⟩ := translatedPredecessor_stateOf (q := q) hT
  rw [hRq]
  have hstep : step (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2 =
      -(predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 := by
    rw [predData_fst, ← step_add_two, add_two_add_two]
  have hTs : TransAt L B (step (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2)
      (markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1).1
      (markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1).2.1 := by
    rw [hstep]; exact hT'
  obtain ⟨hm2, hS⟩ := translatedSuccessor_stateOf
    (p := ⟨markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1, hm⟩) hTs
  rw [hS]
  have hrt := markedShift_neg_markedShift hT hR
  have hsucc : succIdx B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2
      (markedShift L B (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1) = j := by
    have hφ := strictMono_affinePhase (a := Profile B q.1.1 q.1.2.1
      (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1) hT.1
    have hc := succData_cov (s := q.1.2.2)
      (s' := (q.1.2.2 - Profile B q.1.1 q.1.2.1
        (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1) /
        mShift B q.1.1 (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 q.1.2.1)
      hφ (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).1 hT.2.2.2 rfl 0
      (predData (Profile B q.1.1 q.1.2.1) q.1.2.2 (0, j)).2
    have hps := succData_predData q.2.2.1 q.2.2.2
    unfold succIdx
    refine (congrArg Prod.snd hc).trans ?_
    simp only [zero_add]
    exact congrArg Prod.snd hps
  have key : ∀ (k : Fin 4) (x : LevelBase) (_ : k = j) (_ : x = q.1) (hm : x ∈ OutSet L B k),
      stateOf k ⟨x, hm⟩ = stateOf j q := by
    intro k x hk hx hm
    subst hk; subst hx; rfl
  refine key _ _ hsucc ?_ hm2
  rw [hstep]
  exact hrt

end AhlbergHoffman.A2.PartB.CornerFlux
