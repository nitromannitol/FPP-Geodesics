/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Bijective maps assembled from countably many preserving maps -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.RowVelocity

/-- A bijective measurable map, assembled on a countable measurable partition from
measure-preserving equivalences, preserves the measure. Finiteness is not required. -/
theorem measurePreserving_of_countable_pieces {X I : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] (μ : Measure X)
    (F : I → X ≃ᵐ X) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (a : X → I) (ha : Measurable a) (T : X → X) (hTm : Measurable T)
    (hTb : Function.Bijective T) (hT : ∀ w, T w = F (a w) w) :
    MeasurePreserving T μ μ := by
  have hTe : MeasurableEmbedding T := hTm.measurableEmbedding hTb.1
  have himage (A : Set X) (hA : MeasurableSet A) : μ (T '' A) = μ A := by
    let B : I → Set X := fun i => A ∩ a ⁻¹' {i}
    have hB (i : I) : MeasurableSet (B i) := hA.inter (ha (measurableSet_singleton i))
    have hU : ⋃ i, B i = A := by
      ext w
      simp only [mem_iUnion, B, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨a w, hw, rfl⟩⟩
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      apply disjoint_left.2
      rintro w ⟨_, hi⟩ ⟨_, hj⟩
      exact hij (hi.symm.trans hj)
    have hdi : Pairwise (fun i j => Disjoint (T '' B i) (T '' B j)) := by
      intro i j hij
      exact (hd hij).image hTb.1.injOn (subset_univ _) (subset_univ _)
    have he (i : I) : μ (T '' B i) = μ (B i) := by
      have hset : T '' B i = F i '' B i := by
        apply image_congr
        intro w hw
        rw [hT, show a w = i from hw.2]
      rw [hset]
      have hh := (hF i).measure_preimage ((F i).measurableSet_image.2 (hB i)).nullMeasurableSet
      rw [preimage_image_eq _ (F i).injective] at hh
      exact hh.symm
    calc
      μ (T '' A) = μ (⋃ i, T '' B i) := by rw [← image_iUnion, hU]
      _ = ∑' i, μ (T '' B i) := measure_iUnion hdi fun i => hTe.measurableSet_image.2 (hB i)
      _ = ∑' i, μ (B i) := tsum_congr he
      _ = μ A := by rw [← measure_iUnion hd hB, hU]
  refine ⟨hTm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hTm hA]
  have hh := himage (T ⁻¹' A) (hTm hA)
  rw [image_preimage_eq A hTb.2] at hh
  exact hh.symm

theorem measurePreserving_count_equiv {I : Type*} [MeasurableSpace I]
    (e : I ≃ᵐ I) : MeasurePreserving e Measure.count Measure.count := by
  refine ⟨e.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply e.measurable hA, Measure.count_apply (hA.preimage e.measurable),
    Measure.count_apply hA, encard_preimage_of_bijective e.bijective]

end AhlbergHoffman.A2.PartC.RowVelocity
