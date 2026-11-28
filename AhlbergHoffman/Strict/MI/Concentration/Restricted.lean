/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.FinitePaths
public import AhlbergHoffman.Strict.MI.Clipping.Theorem

/-! # The finite restriction of the clipped passage time -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

/-- Minimum clipped cost among self-avoiding paths from zero to `z` of length at most `N`.
The explicit bound on the coordinate distance certifies that the family is nonempty. -/
def restrictedClippedTime (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ)
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) (ω : Config) : ℝ :=
  minCost (pathFamily (Bridge.toVertex 0) (Bridge.toVertex z) N)
    (pathFamily_nonempty hN) (Bridge.configEquiv (clipConfig M ω))

theorem measurable_restrictedClippedTime (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ)
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) : Measurable (restrictedClippedTime M z N hN) :=
  measurable_minCost.comp (Bridge.configEquiv.measurable.comp (measurable_clipConfig M))

theorem clipped_passageTime_le_restricted (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ)
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) (ω : Config) :
    (passageTime (clipConfig M ω) 0 z : ℝ) ≤ restrictedClippedTime M z N hN ω := by
  rw [Bridge.passageTime_eq]
  exact passageTime_le_minCost_pathFamily hN _

theorem restrictedClippedTime_le_walkCost (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ)
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) (ω : Config) (path : grid.Walk 0 z)
    (hp : path.IsPath) (hlen : path.length ≤ N) :
    restrictedClippedTime M z N hN ω ≤ clippedWalkCost ω M path := by
  rw [clippedWalkCost_eq, ← Bridge.walkCost_walkEquiv]
  apply minCost_pathFamily_le_walkCost (u := Bridge.toVertex 0) (v := Bridge.toVertex z)
    hN _ (Bridge.walkEquiv 0 z path)
  · exact (Bridge.isPath_walkEquiv path).mpr hp
  · rwa [Bridge.length_walkEquiv]

theorem restrictedClippedTime_eq_of_selected_length_le {M : ℝ≥0} {z : ℤ × ℤ} {N : ℕ}
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) {ω : Config} {path : grid.Walk 0 z}
    (hp : IsSelectedGeodesic ω M path) (hlen : path.length ≤ N) :
    restrictedClippedTime M z N hN ω = (passageTime (clipConfig M ω) 0 z : ℝ) :=
  le_antisymm ((restrictedClippedTime_le_walkCost M z N hN ω path hp.1 hlen).trans_eq
    (selected_cost_eq_clippedPassageTime hp)) (clipped_passageTime_le_restricted M z N hN ω)

/-- The entropy bound for bounded weights applied to the concrete finite restriction, under the original
environment law. -/
theorem measure_restrictedClippedTime_deviation_le {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ) (hN : l1Dist 0 (Bridge.toVertex z) ≤ N)
    {t : ℝ} (ht : 0 < t) :
    P {ω | t < |restrictedClippedTime M z N hN ω - ∫ ω', restrictedClippedTime M z N hN ω' ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / ((4 * Real.exp 1) * (N * (M : ℝ) ^ 2 + M * t))))) := by
  let q : Config → CurvatureVariance.Config 1 := Bridge.configEquiv ∘ clipConfig M
  have hqm : Measurable q := Bridge.configEquiv.measurable.comp (measurable_clipConfig M)
  let Q := P.map q
  let ν := F.map (clipWeight M)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clipWeight M).aemeasurable).mpr inferInstance
  have hQ : Q = (P.map (clipConfig M)).map Bridge.configEquiv :=
    (Measure.map_map Bridge.configEquiv.measurable (measurable_clipConfig M)).symm
  have hIID : CurvatureVariance.IsIIDWeights Q ν := by
    rw [hQ]
    exact (Bridge.isIIDWeights_map_iff _ _).mp (isIIDWeights_map_clipConfig hPF M)
  have hbound : ∀ᵐ y : ℝ≥0 ∂ν, (y : ℝ) ≤ M := by
    apply (ae_map_iff (measurable_clipWeight M).aemeasurable
      (measurableSet_le measurable_id.coe_nnreal_real measurable_const)).mpr
    exact ae_of_all _ fun y => by
      rw [clipWeight_coe]
      exact_mod_cast min_le_right y M
  have h := measure_abs_minCost_sub_gt_le_nonneg hIID M.coe_nonneg hbound
    (pathFamily (Bridge.toVertex 0) (Bridge.toVertex z) N) (pathFamily_nonempty hN)
    (fun S hS => card_le_of_mem_pathFamily hS) ht
  rw [Measure.map_apply hqm (measurableSet_lt measurable_const
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (measurable_minCost.sub measurable_const).norm))] at h
  have hi : (∫ ω, minCost (pathFamily (Bridge.toVertex 0) (Bridge.toVertex z) N)
      (pathFamily_nonempty hN) ω ∂Q) = ∫ ω, restrictedClippedTime M z N hN ω ∂P := by
    exact integral_map hqm.aemeasurable measurable_minCost.aestronglyMeasurable
  rw [hi] at h
  exact h

end AhlbergHoffman.Strict.MI
