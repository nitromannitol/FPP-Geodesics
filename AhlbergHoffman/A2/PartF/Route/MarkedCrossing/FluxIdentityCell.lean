/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityLocal
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integrating the signed cell observable

Helpers for the marked flux identity. Integrate the local pairing formula in
time and level using the fixed-environment representation of the cell current.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- The difference of the outgoing vertical step and the preceding cell displacement. -/
noncomputable def cellVerticalDifference {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) : ℝ :=
  (verticalStep ξ.i : ℝ) - (verticalStep (predEdge (Profile B ξ.ω ξ.t) ξ.s ξ.q ξ.i) : ℝ)

/-- At a fixed environment, the signed cell observable integrates to horizontal profile increments. -/
theorem integral_cellVerticalDifference (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config)
    (hint : Integrable cellVerticalDifference (currentMeasure (Measure.dirac ω) L B)) :
    (∫ ξ, cellVerticalDifference ξ ∂currentMeasure (Measure.dirac ω) L B) =
      ∫ t in Ioo 0 (L ω),
        Profile B ω t (corner 0 1) - Profile B ω t (corner 0 0) +
          Profile B ω t (corner 0 2) - Profile B ω t (corner 0 3) := by
  classical
  let ν : Fin 4 → Measure (CrossingState L B) := fun i =>
    (((volume : Measure ℝ).prod volume).comap
      (Subtype.val : sliceOutgoing L B ω i → ℝ × ℝ)).map sliceOutgoingState
  have hcur : currentMeasure (Measure.dirac ω) L B = ∑ i, ν i :=
    currentMeasure_dirac_eq_slices L B ω
  have hI (i : Fin 4) : Integrable cellVerticalDifference (ν i) := by
    apply hint.mono_measure
    rw [hcur]
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ ν j A)) (Finset.mem_univ i)
  let F : Fin 4 → ℝ × ℝ → ℝ := fun i p => localVerticalDifference (Profile B ω p.1) i p.2
  have he (i : Fin 4) (p : sliceOutgoing L B ω i) :
      cellVerticalDifference (sliceOutgoingState p) = F i p.1 := by
    have hout := p.2.2.2
    change IsOutgoing (Profile B ω p.1.1) p.1.2 0 i at hout
    simp only [cellVerticalDifference, sliceOutgoingState, stateOf, F,
      localVerticalDifference, hout, ite_eq_left, predEdge]
  have hIF (i : Fin 4) : IntegrableOn (F i) (sliceOutgoing L B ω i) ((volume : Measure ℝ).prod volume) := by
    have hs : MeasurableSet (sliceOutgoing L B ω i) := measurable_outSet_section L B ω i
    change Integrable (F i) (((volume : Measure ℝ).prod volume).restrict (sliceOutgoing L B ω i))
    rw [← map_comap_subtype_coe hs]
    apply (MeasurableEmbedding.subtype_coe hs).integrable_map_iff.mpr
    exact (((measurableEmbedding_sliceOutgoingState L B ω i).integrable_map_iff).mp (hI i)).congr
      (ae_of_all _ (he i))
  let G : Fin 4 → ℝ × ℝ → ℝ := fun i => (sliceOutgoing L B ω i).indicator (F i)
  have hIG (i : Fin 4) : Integrable (G i) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff (measurable_outSet_section L B ω i)).mpr (hIF i)
  have hIsum : Integrable (fun p => ∑ i : Fin 4, G i p) ((volume : Measure ℝ).prod volume) :=
    integrable_finsetSum _ (fun i _ => hIG i)
  calc
    (∫ ξ, cellVerticalDifference ξ ∂currentMeasure (Measure.dirac ω) L B) =
        ∑ i : Fin 4, ∫ p in sliceOutgoing L B ω i, F i p ∂((volume : Measure ℝ).prod volume) := by
      rw [hcur, integral_finsetSum_measure (fun i _ => hI i)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(measurableEmbedding_sliceOutgoingState L B ω i).integral_map]
      have hs : MeasurableSet (sliceOutgoing L B ω i) := measurable_outSet_section L B ω i
      rw [← integral_subtype_comap hs (F i)]
      exact integral_congr_ae (ae_of_all _ (he i))
    _ = ∫ p, ∑ i : Fin 4, G i p ∂((volume : Measure ℝ).prod volume) := by
      rw [integral_finsetSum Finset.univ (fun i _ => hIG i)]
      apply Finset.sum_congr rfl
      intro i hi
      exact (integral_indicator (measurable_outSet_section L B ω i)).symm
    _ = ∫ t, ∫ s, ∑ i : Fin 4, G i (t, s) := integral_prod _ hIsum
    _ = ∫ t in Ioo 0 (L ω),
        Profile B ω t (corner 0 1) - Profile B ω t (corner 0 0) +
          Profile B ω t (corner 0 2) - Profile B ω t (corner 0 3) := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      apply ae_of_all
      intro t
      by_cases ht : t ∈ Ioo 0 (L ω)
      · rw [indicator_of_mem ht]
        have hreg : ∀ᵐ s : ℝ, ∀ x, Profile B ω t x ≠ s := by
          have hh : ∀ᵐ s : ℝ, s ∉ range (Profile B ω t) := by
            apply ae_iff.mpr
            simpa only [not_not, ofPred_mem_eq] using
              (Set.countable_range (Profile B ω t)).measure_zero volume
          filter_upwards [hh] with s hs x hx
          exact hs ⟨x, hx⟩
        calc
          (∫ s, ∑ i : Fin 4, G i (t, s)) =
              ∫ s, ∑ i : Fin 4, localVerticalDifference (Profile B ω t) i s := by
            apply integral_congr_ae
            filter_upwards [hreg] with s hs
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hout : IsOutgoing (Profile B ω t) s 0 i
            · have hp : (t, s) ∈ sliceOutgoing L B ω i := ⟨ht, hs, hout⟩
              exact indicator_of_mem hp (F i)
            · have hp : (t, s) ∉ sliceOutgoing L B ω i := fun h => hout h.2.2
              simp only [G, indicator_of_notMem hp, localVerticalDifference, hout, ite_false]
          _ = _ := (integral_sum_localVerticalDifference (Profile B ω t)).2
      · rw [indicator_of_notMem ht]
        have hz : (fun s => ∑ i : Fin 4, G i (t, s)) = 0 := by
          funext s
          apply Finset.sum_eq_zero
          intro i hi
          have hp : (t, s) ∉ sliceOutgoing L B ω i := fun h => ht h.1
          exact indicator_of_notMem hp (F i)
        change (∫ s, ∑ i : Fin 4, G i (t, s)) = 0
        rw [hz]
        exact integral_zero _ _

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
