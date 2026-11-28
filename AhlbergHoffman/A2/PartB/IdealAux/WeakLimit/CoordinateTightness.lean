/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.RetainedCoordinate

/-!
# Tightness of the weight, path, and arrow coordinates

The weight and path coordinate marginals are fixed probability laws, and each arrow coordinate
lies in a fixed finite set. These give uniform compact bounds along the square averages.
-/

@[expose] public section

open MeasureTheory
open AhlbergHoffman
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Every fixed probability law on the marked-coordinate space admits compact approximations. -/
theorem exists_compact_weakCoord_complement_le (κ : ProbabilityMeasure WeakCoord)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set WeakCoord, IsCompact K ∧ (κ : Measure WeakCoord) Kᶜ ≤ ε := by
  have htight : IsTightMeasureSet {(κ : Measure WeakCoord)} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hbound⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) ε hε
  exact ⟨K, hK, hbound (κ : Measure WeakCoord) (Set.mem_singleton (κ : Measure WeakCoord))⟩

/-- The square-average weight-coordinate law is independent of the finite target and square. -/
theorem averagedFiniteTargetLaw_weightCoordinate_tight
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (e : Edge) {N : ℕ → ℕ}
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set WeakCoord, IsCompact K ∧ ∀ n,
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
        ((weakStateCoordinate (weakWeightIndex e)) ⁻¹' Kᶜ) ≤ ε := by
  let κ := (retainedMarkProbabilityLaw P G hG).map (retainedWeightCoordinate e)
  obtain ⟨K, hK, hKκ⟩ := exists_compact_weakCoord_complement_le κ hε
  refine ⟨K, hK, fun n => ?_⟩
  have hlaw := averagedFiniteTargetLaw_map_weightCoordinate hG hcov hP e (N n) n
  have hlaw' : Measure.map (weakStateCoordinate (weakWeightIndex e))
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState) = (κ : Measure WeakCoord) := by
    change Measure.map (weakStateCoordinate (weakWeightIndex e))
        (averagedFiniteTargetLaw P G (N n) n : Measure WeakState) =
      Measure.map (retainedWeightCoordinate e) (retainedMarkLaw P G)
    exact hlaw
  calc
    _ = (Measure.map (weakStateCoordinate (weakWeightIndex e))
        (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)) Kᶜ := by
          symm
          exact Measure.map_apply (measurable_weakStateCoordinate _) hK.isClosed.measurableSet.compl
    _ = (κ : Measure WeakCoord) Kᶜ := by rw [hlaw']
    _ ≤ ε := hKκ

/-- The square-average path-coordinate law is independent of the finite target and square. -/
theorem averagedFiniteTargetLaw_pathCoordinate_tight
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (x : WeakVertex) (k : ℕ) {N : ℕ → ℕ}
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set WeakCoord, IsCompact K ∧ ∀ n,
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
        ((weakStateCoordinate (weakFamilyIndex x k)) ⁻¹' Kᶜ) ≤ ε := by
  let κ := (retainedMarkProbabilityLaw P G hG).map (retainedPathCoordinate x k)
  obtain ⟨K, hK, hKκ⟩ := exists_compact_weakCoord_complement_le κ hε
  refine ⟨K, hK, fun n => ?_⟩
  have hlaw := averagedFiniteTargetLaw_map_pathCoordinate hG hcov hP x k (N n) n
  have hlaw' : Measure.map (weakStateCoordinate (weakFamilyIndex x k))
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState) = (κ : Measure WeakCoord) := by
    change Measure.map (weakStateCoordinate (weakFamilyIndex x k))
        (averagedFiniteTargetLaw P G (N n) n : Measure WeakState) =
      Measure.map (retainedPathCoordinate x k) (retainedMarkLaw P G)
    exact hlaw
  calc
    _ = (Measure.map (weakStateCoordinate (weakFamilyIndex x k))
        (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)) Kᶜ := by
          symm
          exact Measure.map_apply (measurable_weakStateCoordinate _) hK.isClosed.measurableSet.compl
    _ = (κ : Measure WeakCoord) Kᶜ := by rw [hlaw']
    _ ≤ ε := hKκ

/-- The finite-target arrow at a fixed vertex lies in the four unit directions. -/
def weakArrowCoordinateSupport : Set WeakCoord :=
  Set.range fun k : Fin 4 => (0, (Planar.unitVec k, (0 : ℝ)))

theorem compact_weakArrowCoordinateSupport : IsCompact weakArrowCoordinateSupport := by
  unfold weakArrowCoordinateSupport
  exact (Set.finite_range (fun k : Fin 4 => (0, (Planar.unitVec k, (0 : ℝ))))).isCompact

theorem weakStateShift_finiteTarget_arrow_mem (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (x z : WeakVertex) (ω : Config) :
    weakStateCoordinate (weakArrowIndex x)
      (weakStateShift z (finiteTargetState G N ω)) ∈ weakArrowCoordinateSupport := by
  refine ⟨finiteTargetDirection ω (x + z) (G ω 0 N), ?_⟩
  simp [ weakStateCoordinate, weakStateShift, finiteTargetState,
    weakStateMk, finiteTargetDisplacement]

/-- Arrow-coordinate tightness holds with zero error uniformly in the finite target and square. -/
theorem averagedFiniteTargetLaw_arrowCoordinate_tight
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (x : WeakVertex) {N : ℕ → ℕ} :
    ∀ n, (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
      ((weakStateCoordinate (weakArrowIndex x)) ⁻¹'
        weakArrowCoordinateSupportᶜ) = 0 := by
  intro n
  have hA : MeasurableSet ((weakStateCoordinate (weakArrowIndex x)) ⁻¹'
      weakArrowCoordinateSupportᶜ) := by
    exact (compact_weakArrowCoordinateSupport.isClosed.measurableSet.compl).preimage
      (measurable_weakStateCoordinate _)
  rw [averagedFiniteTargetLaw_apply hG (N n) n hA]
  have hterm (z : WeakVertex) :
      P ((fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
        ((weakStateCoordinate (weakArrowIndex x)) ⁻¹'
          weakArrowCoordinateSupportᶜ)) = 0 := by
    have hpre : (fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
        ((weakStateCoordinate (weakArrowIndex x)) ⁻¹'
          weakArrowCoordinateSupportᶜ) = ∅ := by
      ext ω
      simp [weakStateShift_finiteTarget_arrow_mem G (N n) x z ω]
    rw [hpre, measure_empty]
  have hterm' (z : WeakVertex) :
      P (((fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
          (weakStateCoordinate (weakArrowIndex x) ⁻¹'
            weakArrowCoordinateSupport))ᶜ) = 0 := by
    rw [← Set.preimage_compl]
    exact hterm z
  simp [hterm']

end AhlbergHoffman.A2.PartB.Ideal
