/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Flux

/-!
# The finite invariant current

The level measure integrated against the directed occurrences leaving the reference cell is a
finite measure on the crossing states; the successor, with the new cell moved back to the
reference cell, preserves it, and its mean displacement is the flux vector of the slope `b - a`.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem toPlane_step_zero : toPlane (step 0) = !₂[(0 : ℝ), -1] := by
  ext k; fin_cases k <;> simp [toPlane, step]

theorem toPlane_step_one : toPlane (step 1) = !₂[(1 : ℝ), 0] := by
  ext k; fin_cases k <;> simp [toPlane, step]

theorem toPlane_step_two : toPlane (step 2) = !₂[(0 : ℝ), 1] := by
  ext k; fin_cases k <;> simp [toPlane, step]

theorem toPlane_step_three : toPlane (step 3) = !₂[(-1 : ℝ), 0] := by
  ext k; fin_cases k <;> simp [toPlane, step]

theorem toPlane_corner_zero : toPlane (corner 0 0) = 0 := by
  ext j; fin_cases j <;> simp [toPlane, corner]

theorem toPlane_corner_one : toPlane (corner 0 1) = !₂[(1 : ℝ), 0] := by
  ext j; fin_cases j <;> simp [toPlane, corner]

theorem toPlane_corner_two : toPlane (corner 0 2) = !₂[(1 : ℝ), 1] := by
  ext j; fin_cases j <;> simp [toPlane, corner]

/-- The mean displacement of the current is the signed sum of the masses of the four edges. -/
theorem integral_displacement_eq (P : Measure Config)
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L)
    (hfin : ∀ i, levelMeasure P L (OutSet L B i) < ∞) :
    ∫ ξ, crossingDisplacement L B ξ ∂currentMeasure P L B =
      ∑ i : Fin 4, (levelMeasure P L (OutSet L B i)).toReal • toPlane (step i) := by
  unfold currentMeasure
  have hmeas : ∀ i : Fin 4, Measurable (stateOf (L := L) (B := B) i) := measurable_stateOf
  have hfm : ∀ i : Fin 4, IsFiniteMeasure
      ((levelMeasure P L).comap (Subtype.val : OutSet L B i → LevelBase)) := fun i => ⟨by
    rw [(MeasurableEmbedding.subtype_coe (measurableSet_outSet hd hL i)).comap_apply,
      image_univ, Subtype.range_coe]
    exact hfin i⟩
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 4)), Integrable (crossingDisplacement L B)
      (((levelMeasure P L).comap (Subtype.val : OutSet L B i → LevelBase)).map (stateOf i)) := by
    intro i _
    have := hfm i
    rw [integrable_map_measure (measurable_crossingDisplacement.aestronglyMeasurable)
      (hmeas i).aemeasurable]
    show Integrable (fun _ : OutSet L B i => toPlane (step i)) _
    exact integrable_const _
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hfm i
  rw [integral_map (hmeas i).aemeasurable measurable_crossingDisplacement.aestronglyMeasurable]
  have hc : ∀ p : OutSet L B i, crossingDisplacement L B (stateOf i p) = toPlane (step i) :=
    fun p => rfl
  simp_rw [hc]
  rw [integral_const, Measure.real,
    (MeasurableEmbedding.subtype_coe (measurableSet_outSet hd hL i)).comap_apply,
    image_univ, Subtype.range_coe]

/-- **The finite invariant current.**  The level measure integrated against the directed
occurrences leaving the reference cell is a finite measure `M` on the crossing states, supported on
an invariant set `X` of reference states on which the translated successor is a bijection with
inverse the translated predecessor; both preserve `M`; the joint law of environment, parameter
and level is absolutely continuous with respect to the level measure; and the mean displacement is
`rotSlope (b - a) = (-(b-a) e₂, (b-a) e₁)`. -/
theorem exists_finite_invariantCurrent
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
    {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z)
      (levelMeasure P L) (levelMeasure P L))
    (hmeans : ∀ z, ∫ ω, Bb ω 0 z - Ba ω 0 z ∂P = (b - a) (toPlane z)) :
    ∃ (M : Measure (CrossingState L B)) (X : Set (CrossingState L B)),
      IsFiniteMeasure M ∧ MeasurableSet X ∧ M Xᶜ = 0 ∧ (∀ ξ ∈ X, ξ.q = 0) ∧
      BijOn (translatedSuccessor L B) X X ∧ BijOn (translatedPredecessor L B) X X ∧
      (∀ ξ ∈ X, translatedPredecessor L B (translatedSuccessor L B ξ) = ξ ∧
        translatedSuccessor L B (translatedPredecessor L B ξ) = ξ) ∧
      MeasurePreserving (translatedSuccessor L B) M M ∧
      MeasurePreserving (translatedPredecessor L B) M M ∧
      Measure.map (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s))) M ≪ levelMeasure P L ∧
      Measure.map (crossingEnvironment L B) M ≪ P ∧
      ∫ ξ, crossingDisplacement L B ξ ∂M =
        !₂[-(b - a) !₂[(0 : ℝ), 1], (b - a) !₂[(1 : ℝ), 0]] := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hfin : ∀ i, levelMeasure P L (OutSet L B i) < ∞ :=
    levelMeasure_outSet_lt_top P hP hfam hpath
  have hMfin : IsFiniteMeasure (currentMeasure P L B) := ⟨by
    rw [currentMeasure_apply P hd hL MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      lt_of_le_of_lt (measure_mono (pull_subset i _)) (hfin i)⟩
  refine ⟨currentMeasure P L B, OrbitSet L B, hMfin, measurableSet_orbitSet hd hL,
    currentMeasure_orbitSet_compl P hP hfam hpath hshift, fun ξ h => (h 0).1.1,
    bijOn_orbitSet, bijOn_orbitSet_pred, fun ξ h => ⟨(h 0).1.2.1, (h 0).1.2.2⟩,
    measurePreserving_translatedSuccessor P hP hfam hpath hshift,
    measurePreserving_translatedPredecessor P hP hfam hpath hshift,
    currentMeasure_map_ac P hd hL, currentMeasure_env_ac P hd hL, ?_⟩
  rw [integral_displacement_eq P hd hL hfin, Fin.sum_univ_four]
  have h0 := toReal_outSet_sub_inSet P hP hfam hpath hmeans 0
  have h1 := toReal_outSet_sub_inSet P hP hfam hpath hmeans 1
  have e0 := levelMeasure_outSet_add_two P hP hfam hpath hshift 0
  have e1 := levelMeasure_outSet_add_two P hP hfam hpath hshift 1
  have c0 : (0 : Fin 4) + 2 = 2 := by decide
  have c1 : (1 : Fin 4) + 2 = 3 := by decide
  have c10 : (0 : Fin 4) + 1 = 1 := by decide
  have c11 : (1 : Fin 4) + 1 = 2 := by decide
  rw [c0] at e0
  rw [c1] at e1
  rw [c10, toPlane_corner_one, toPlane_corner_zero, map_zero] at h0
  rw [c11, toPlane_corner_two, toPlane_corner_one] at h1
  rw [← e0] at h0
  rw [← e1] at h1
  have hl : (b - a) !₂[(1 : ℝ), 1] = (b - a) !₂[(1 : ℝ), 0] + (b - a) !₂[(0 : ℝ), 1] := by
    rw [← map_add]; congr 1; ext j; fin_cases j <;> simp
  rw [toPlane_step_zero, toPlane_step_one, toPlane_step_two, toPlane_step_three]
  simp only [sub_apply] at h0 h1 hl
  ext j
  fin_cases j <;> simp <;> linarith

end AhlbergHoffman.A2.PartB.CornerFlux
