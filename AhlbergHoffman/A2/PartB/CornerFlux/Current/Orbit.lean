/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Absolute

/-!
# The orbit-invariant set carries a bijection
-/

@[expose] public section

open MeasureTheory Set Function

namespace AhlbergHoffman.A2.PartB.CornerFlux

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem orbitSet_succ_mem {ξ : CrossingState L B} (h : ξ ∈ OrbitSet L B) :
    translatedSuccessor L B ξ ∈ OrbitSet L B := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [← iterate_succ_apply]; exact (h (n + 1)).1
  · cases n with
    | zero => exact (h 1).1
    | succ k =>
      have e : translatedPredecessor L B (translatedSuccessor L B ξ) = ξ := (h 0).1.2.1
      rw [iterate_succ_apply, e]
      exact (h k).2

theorem orbitSet_pred_mem {ξ : CrossingState L B} (h : ξ ∈ OrbitSet L B) :
    translatedPredecessor L B ξ ∈ OrbitSet L B := by
  intro n
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => exact (h 1).2
    | succ k =>
      have e : translatedSuccessor L B (translatedPredecessor L B ξ) = ξ := (h 0).1.2.2
      rw [iterate_succ_apply, e]
      exact (h k).1
  · rw [← iterate_succ_apply]; exact (h (n + 1)).2

theorem measurableSet_orbitSet
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) : MeasurableSet (OrbitSet L B) := by
  have hI := measurableSet_inverseSet hd hL
  have hS := measurable_translatedSuccessor hd hL
  have hR := measurable_translatedPredecessor hd hL
  have : OrbitSet L B = ⋂ n : ℕ, ((translatedSuccessor L B)^[n] ⁻¹' InverseSet L B ∩
      (translatedPredecessor L B)^[n] ⁻¹' InverseSet L B) := by
    ext ξ; simp [OrbitSet]
  rw [this]
  exact MeasurableSet.iInter fun n =>
    (hS.iterate n hI).inter (hR.iterate n hI)

theorem currentMeasure_orbitSet_compl (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    currentMeasure P L B (OrbitSet L B)ᶜ = 0 := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hR := measurePreserving_translatedPredecessor P hP hfam hpath hshift
  have hI := measurableSet_inverseSet hd hL
  have h0 := currentMeasure_inverseSet_compl P hP hfam hpath hshift
  have : (OrbitSet L B)ᶜ ⊆ ⋃ n : ℕ, ((translatedSuccessor L B)^[n] ⁻¹' (InverseSet L B)ᶜ ∪
      (translatedPredecessor L B)^[n] ⁻¹' (InverseSet L B)ᶜ) := by
    intro ξ hξ
    simp only [OrbitSet, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or] at hξ
    obtain ⟨n, hn⟩ := hξ
    simp only [mem_iUnion, mem_union, mem_preimage, mem_compl_iff]
    exact ⟨n, hn⟩
  refine measure_mono_null this (measure_iUnion_null fun n => measure_union_null ?_ ?_)
  · rw [(hS.iterate n).measure_preimage hI.compl.nullMeasurableSet]; exact h0
  · rw [(hR.iterate n).measure_preimage hI.compl.nullMeasurableSet]; exact h0

theorem bijOn_orbitSet :
    BijOn (translatedSuccessor L B) (OrbitSet L B) (OrbitSet L B) := by
  refine ⟨fun ξ h => orbitSet_succ_mem h, ?_, ?_⟩
  · intro ξ hξ ζ hζ h
    have a := (hξ 0).1.2.1
    have b := (hζ 0).1.2.1
    simp only [iterate_zero, id] at a b
    rw [← a, ← b, h]
  · intro ξ hξ
    refine ⟨translatedPredecessor L B ξ, orbitSet_pred_mem hξ, ?_⟩
    exact (hξ 0).1.2.2

theorem bijOn_orbitSet_pred :
    BijOn (translatedPredecessor L B) (OrbitSet L B) (OrbitSet L B) := by
  refine ⟨fun ξ h => orbitSet_pred_mem h, ?_, ?_⟩
  · intro ξ hξ ζ hζ h
    have a := (hξ 0).1.2.2
    have b := (hζ 0).1.2.2
    simp only [iterate_zero, id] at a b
    rw [← a, ← b, h]
  · intro ξ hξ
    refine ⟨translatedSuccessor L B ξ, orbitSet_succ_mem hξ, ?_⟩
    exact (hξ 0).1.2.1

end AhlbergHoffman.A2.PartB.CornerFlux
