/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P024
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- A uniform bound `CN` on the mean of the normalized negative part of the phased slot links, for every run of the mean schedule, stated for the actual phased objects, with no input record assumed. -/
theorem exists_uniform_phasedNegativeMean_obligation
    (hP024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le)
     :
    ∃ CN : ℝ, 0<CN ∧ ∀ T : Schedule μ,
      ∀ I : Run P p (Recipes.Integrator.LinkCoding.MomentEstimates.meanSchedule T 66),
      ∀ a, (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω/I.β)) 0 ∂I.Q F) ≤ CN := by
  refine ⟨phasedNegativeConstant 66, ?_, fun T I a => ?_⟩
  · exact mul_pos (by norm_num)
      (Recipes.Integrator.LinkCoding.MomentEstimates.negativeMeanConstant_pos _)
  · have hside := Recipes.Integrator.LinkCoding.MomentEstimates.meanSchedule_side T 66 le_rfl I
    have h := hP024 hPF hp hMoment hμ I hside.phase hside.scale
      (by rw [hside.plan_radius]) a
    rw [hside.plan_radius] at h
    exact h

/-- Discharge the listed closed source lemmas. -/
theorem exists_uniform_phasedNegativeMean  :
    ∃ CN : ℝ, 0<CN ∧ ∀ T : Schedule μ,
      ∀ I : Run P p (Recipes.Integrator.LinkCoding.MomentEstimates.meanSchedule T 66),
      ∀ a, (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω/I.β)) 0 ∂I.Q F) ≤ CN := by
  apply exists_uniform_phasedNegativeMean_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP024 := @AhlbergHoffman.Strict.R415.Closure.negative_phasedX_mean_le)

end AhlbergHoffman.Strict.R415.Closure
