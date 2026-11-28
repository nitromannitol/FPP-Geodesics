/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedRoad
public import AhlbergHoffman.Strict.Roads.RestrictedCost
public import AhlbergHoffman.Strict.Statements.Roads.PrivateField
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact period expectations of the confined patch rule

The mean uses the original iid environment. No single-edge first moment is
needed: integrability is inherited from the confined patch competitor.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace AhlbergHoffman.Strict.Roads

variable (V : Finset (ℤ × ℤ)) (z : ℤ × ℤ) [Nonempty (RestrictedPath V 0 z)]

theorem restrictedPatch_period_eq (hz : z ≠ 0) (m : ℕ+) (ω : Config) (i : ℤ) :
    roadPeriodCost ω (restrictedPatchWalk V z hz m ω) i =
      ∑ j ∈ Finset.range (m : ℕ),
        (restrictedCost V 0 z (ω ∘ Bridge.edgeShift ((i * (m : ℤ) + j) • z)) : ℝ) :=
  roadPeriodCost_scaledConcatenated hz (restrictedPatches V z ω) ω m i

theorem restrictedPatch_cutPoint (hz : z ≠ 0) (m : ℕ+) (ω : Config) (i : ℤ) :
    walkPoint (restrictedPatchWalk V z hz m ω) (cutParameter (restrictedPatchWalk V z hz m ω) i) =
      toPlane ((i * (m : ℤ)) • z) := by
  change walkPoint (scaleClock (concatenatedWalk hz (restrictedPatches V z ω)) m)
    (cutParameter (scaleClock (concatenatedWalk hz (restrictedPatches V z ω)) m) i) = _
  rw [cutParameter_scaledConcatenated_int]
  change walkPoint (concatenatedWalk hz (restrictedPatches V z ω))
    (blockStart (patchLengths hz (restrictedPatches V z ω)) (i * (m : ℤ))) = _
  rw [walkPoint_int]
  exact congrArg toPlane (blockVertex_start hz (restrictedPatches V z ω) _)

theorem integrable_restrictedCost_shift {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hi : Integrable (fun ω => (restrictedCost V 0 z ω : ℝ)) P) (w : ℤ × ℤ) :
    Integrable (fun ω => (restrictedCost V 0 z (ω ∘ Bridge.edgeShift w) : ℝ)) P := by
  simpa only [Function.comp_def, Bridge.compEquiv_edgeShift_apply] using
    (Bridge.measurePreserving_edgeShift w hPF).integrable_comp_of_integrable hi

theorem integral_restrictedCost_shift {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (w : ℤ × ℤ) :
    (∫ ω, (restrictedCost V 0 z (ω ∘ Bridge.edgeShift w) : ℝ) ∂P) =
      ∫ ω, (restrictedCost V 0 z ω : ℝ) ∂P := by
  simpa only [Function.comp_def, Bridge.compEquiv_edgeShift_apply] using
    (Bridge.measurePreserving_edgeShift w hPF).integral_comp
      (compEquiv ℝ≥0 (Bridge.edgeShift w)).measurableEmbedding
      (fun ω => (restrictedCost V 0 z ω : ℝ))

theorem integrable_restrictedPatch_period {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hi : Integrable (fun ω => (restrictedCost V 0 z ω : ℝ)) P)
    (hz : z ≠ 0) (m : ℕ+) (i : ℤ) :
    Integrable (fun ω => roadPeriodCost ω (restrictedPatchWalk V z hz m ω) i) P := by
  simp only [restrictedPatch_period_eq]
  exact integrable_finsetSum _ (fun j _ => integrable_restrictedCost_shift V z hPF hi _)

theorem integral_restrictedPatch_period {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hi : Integrable (fun ω => (restrictedCost V 0 z ω : ℝ)) P)
    (hz : z ≠ 0) (m : ℕ+) (i : ℤ) :
    (∫ ω, roadPeriodCost ω (restrictedPatchWalk V z hz m ω) i ∂P) =
      (m : ℝ) * ∫ ω, (restrictedCost V 0 z ω : ℝ) ∂P := by
  simp only [restrictedPatch_period_eq]
  rw [integral_finsetSum _ (fun j _ => integrable_restrictedCost_shift V z hPF hi _)]
  simp only [integral_restrictedCost_shift V z hPF, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem integral_restrictedPatch_signed_period {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hi : Integrable (fun ω => (restrictedCost V 0 z ω : ℝ)) P)
    (hz : z ≠ 0) (m : ℕ+) (h : Plane →L[ℝ] ℝ) (U : PrivateField) :
    letI := U.sampleMeasurable
    (∫ q : Config × (U.Index → U.Sample),
      roadPeriodCost q.1 (restrictedPatchWalk V z hz m q.1) 0 -
        h (walkPoint (restrictedPatchWalk V z hz m q.1)
            (cutParameter (restrictedPatchWalk V z hz m q.1) 1) -
          walkPoint (restrictedPatchWalk V z hz m q.1)
            (cutParameter (restrictedPatchWalk V z hz m q.1) 0))
      ∂(P.prod (Measure.infinitePi U.law))) =
        (m : ℝ) * ((∫ ω, (restrictedCost V 0 z ω : ℝ) ∂P) - h (toPlane z)) := by
  let := U.sampleMeasurable
  have (j : U.Index) := U.probability j
  have h0 (ω : Config) : walkPoint (restrictedPatchWalk V z hz m ω)
      (cutParameter (restrictedPatchWalk V z hz m ω) 0) = 0 := by
    simpa only [Int.cast_zero, zero_mul, zero_smul, Shape.toPlane_zero] using
      restrictedPatch_cutPoint V z hz m ω 0
  have h1 (ω : Config) : walkPoint (restrictedPatchWalk V z hz m ω)
      (cutParameter (restrictedPatchWalk V z hz m ω) 1) = toPlane ((m : ℤ) • z) := by
    simpa only [Int.cast_one, one_mul] using restrictedPatch_cutPoint V z hz m ω 1
  have hinc (ω : Config) : h (walkPoint (restrictedPatchWalk V z hz m ω)
        (cutParameter (restrictedPatchWalk V z hz m ω) 1) -
      walkPoint (restrictedPatchWalk V z hz m ω)
        (cutParameter (restrictedPatchWalk V z hz m ω) 0)) = (m : ℝ) * h (toPlane z) := by
    rw [h1, h0, sub_zero, R418.toPlane_zsmul, map_smul]
    rfl
  simp only [hinc]
  have hprod := integral_fun_fst (μ := P) (ν := Measure.infinitePi U.law)
    (fun ω => roadPeriodCost ω (restrictedPatchWalk V z hz m ω) 0 - (m : ℝ) * h (toPlane z))
  simp only [probReal_univ, one_smul] at hprod
  rw [hprod, integral_sub (integrable_restrictedPatch_period V z hPF hi hz m 0) (integrable_const _),
    integral_restrictedPatch_period V z hPF hi hz m, integral_const,
    probReal_univ, one_smul]
  ring

end AhlbergHoffman.Strict.Roads
