/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Inverse

/-!
# The invariant set of the translated successor
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- Reference states on which the translated successor and predecessor are inverse. -/
def InverseSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) : Set (CrossingState L B) :=
  {ξ | ξ.q = 0 ∧ translatedPredecessor L B (translatedSuccessor L B ξ) = ξ ∧
    translatedSuccessor L B (translatedPredecessor L B ξ) = ξ}

/-- The orbit-invariant set: all forward and backward iterates lie in `InverseSet`. -/
def OrbitSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) : Set (CrossingState L B) :=
  {ξ | ∀ n : ℕ, (translatedSuccessor L B)^[n] ξ ∈ InverseSet L B ∧
    (translatedPredecessor L B)^[n] ξ ∈ InverseSet L B}

theorem measurableSet_inverseSet
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) : MeasurableSet (InverseSet L B) := by
  have hS := measurable_translatedSuccessor hd hL
  have hR := measurable_translatedPredecessor hd hL
  have h0 : MeasurableSet {ξ : CrossingState L B | ξ.q = 0} :=
    (coord_measurable.snd.snd.snd.fst) (measurableSet_singleton (0 : Vertex))
  have h1 : MeasurableSet {ξ : CrossingState L B |
      translatedPredecessor L B (translatedSuccessor L B ξ) = ξ} := by
    have : {ξ : CrossingState L B | translatedPredecessor L B (translatedSuccessor L B ξ) = ξ} =
        {ξ | coord (translatedPredecessor L B (translatedSuccessor L B ξ)) = coord ξ} := by
      ext ξ; exact ⟨fun h => congrArg coord h, fun h => coord_injective h⟩
    rw [this]
    exact measurableSet_eq_fun (coord_measurable.comp (hR.comp hS)) coord_measurable
  have h2 : MeasurableSet {ξ : CrossingState L B |
      translatedSuccessor L B (translatedPredecessor L B ξ) = ξ} := by
    have : {ξ : CrossingState L B | translatedSuccessor L B (translatedPredecessor L B ξ) = ξ} =
        {ξ | coord (translatedSuccessor L B (translatedPredecessor L B ξ)) = coord ξ} := by
      ext ξ; exact ⟨fun h => congrArg coord h, fun h => coord_injective h⟩
    rw [this]
    exact measurableSet_eq_fun (coord_measurable.comp (hS.comp hR)) coord_measurable
  exact h0.inter (h1.inter h2)

theorem stateOf_mem_inverseSet {i : Fin 4} {p : OutSet L B i} (hg : GoodPt L B p.1) :
    stateOf i p ∈ InverseSet L B :=
  ⟨rfl, predecessor_successor_stateOf hg, successor_predecessor_stateOf hg⟩

theorem currentMeasure_inverseSet_compl (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    currentMeasure P L B (InverseSet L B)ᶜ = 0 := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  rw [currentMeasure_apply P hd hL (measurableSet_inverseSet hd hL).compl]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine measure_mono_null (t := {p | ¬ GoodPt L B p}) ?_
    (ae_iff.1 (ae_goodPt P hP hfam hpath hshift))
  intro p hp
  obtain ⟨hpO, hn⟩ := mem_pull.1 hp
  by_contra hg
  exact hn (stateOf_mem_inverseSet (not_not.1 hg))

/-- The translated predecessor preserves the current. -/
theorem measurePreserving_translatedPredecessor (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    MeasurePreserving (translatedPredecessor L B) (currentMeasure P L B)
      (currentMeasure P L B) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hRm := measurable_translatedPredecessor hd hL
  have hnull := currentMeasure_inverseSet_compl P hP hfam hpath hshift
  refine ⟨hRm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hRm hA]
  have h1 := hS.measure_preimage (hRm hA).nullMeasurableSet
  have h2 : translatedSuccessor L B ⁻¹' (translatedPredecessor L B ⁻¹' A) =ᵐ[currentMeasure P L B] A := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    have hae : ∀ᵐ ξ ∂currentMeasure P L B, ξ ∈ InverseSet L B := by
      rw [ae_iff]; exact hnull
    filter_upwards [hae] with ξ hξ
    show translatedPredecessor L B (translatedSuccessor L B ξ) ∈ A ↔ ξ ∈ A
    rw [hξ.2.1]
  rw [← h1, measure_congr h2]

end AhlbergHoffman.A2.PartB.CornerFlux
