/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5.Slab
import Mathlib.Tactic

/-! # Face constants and plan budgets of the witness

The face constants are maxima of the structural budgets (`C₀ = max 1 (max baseline primary)`,
`C₁ = max 0 _`, `CV = max 0 _`, `CTr = max 1 _`, `ROut = max 1 _`) and the cluster constants are
explicit multiples of the radius. The plan sets `links = 2`, `A = 2 X + 2 C₀`,
`δ = min 1 (ε/(100 (L* + 1) C₀))`, `ζ = min 1 _`, and `Kδ, M₀` as maxima containing the required
terms.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5
open Integrator Recipes Recipes.Access Extraction NumericClauses3 NumericClauses4

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

theorem constants_C₀ : ((SOD).schedule.constants f).C₀ =
    max 1 (max (baselineBudget hPF hp hMoment hμ f 66 100)
      ((primaryBudgets hPF hp hMoment hμ).2.1 f 66 100)) := rfl

theorem constants_C₁ : ((SOD).schedule.constants f).C₁ =
    max 0 ((primaryBudgets hPF hp hMoment hμ).1 f 66 100) := rfl

theorem constants_CV : ((SOD).schedule.constants f).CV =
    max 0 ((replacementBudgets hPF hp hMoment hμ).2 f 66 100) := rfl

theorem constants_CTr : ((SOD).schedule.constants f).CTr =
    max 1 ((outputBudgets hPF hp hMoment hμ).1 f 66 100) := rfl

theorem constants_ROut : ((SOD).schedule.constants f).ROut =
    max 1 ((outputBudgets hPF hp hMoment hμ).2 66 ((SOD).radius f)) := rfl

theorem constants_Hstar' : ((SOD).schedule.constants f).Hstar = 10*(((SOD).radius f : ℝ)+1)+1 :=
  rfl

theorem constants_Gstar : ((SOD).schedule.constants f).Gstar = 4*(((SOD).radius f : ℝ)+1) := rfl

theorem constants_Lstar : ((SOD).schedule.constants f).Lstar = 8*(((SOD).radius f : ℝ)+1) := rfl

theorem plan_links : (((SOD).schedule.plan f r).links : ℕ) = 2 := rfl

theorem plan_A : ((SOD).schedule.plan f r).A =
    2*phasedNegativeConstant 66 + 2*((SOD).schedule.constants f).C₀ := rfl

theorem plan_δ : ((SOD).schedule.plan f r).δ =
    min 1 (r.ε/(100*(((SOD).schedule.constants f).Lstar+1)*((SOD).schedule.constants f).C₀)) := rfl

theorem plan_Kδ : ((SOD).schedule.plan f r).Kδ =
    max 0 (max (62*(248*(phasedNegativeConstant 66+1)/((SOD).schedule.plan f r).δ) +
        4*max ((primaryBudgets hPF hp hMoment hμ).2.2.1 f 66 100) 1/((SOD).schedule.plan f r).δ)
      (4*max ((primaryBudgets hPF hp hMoment hμ).2.2.2 f 66 100) 1/((SOD).schedule.plan f r).δ)) :=
  rfl

theorem plan_M₀ : ∃ x y : ℝ, ((SOD).schedule.plan f r).M₀ =
    max 1 (max x (max (248*(phasedNegativeConstant 66+1)/((SOD).schedule.plan f r).δ) y)) :=
  ⟨_, _, rfl⟩

/-- The baseline budget is at most `C₀`. -/
theorem baseline_le_C₀ :
    baselineBudget hPF hp hMoment hμ f 66 100 ≤ ((SOD).schedule.constants f).C₀ := by
  rw [constants_C₀]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The first primary budget is at most `C₁`. -/
theorem primary1_le_C₁ :
    (primaryBudgets hPF hp hMoment hμ).1 f 66 100 ≤ ((SOD).schedule.constants f).C₁ := by
  rw [constants_C₁]
  exact le_max_right _ _

/-- The second primary budget is at most `C₀`. -/
theorem primary2_le_C₀ :
    (primaryBudgets hPF hp hMoment hμ).2.1 f 66 100 ≤ ((SOD).schedule.constants f).C₀ := by
  rw [constants_C₀]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- The replacement budget is at most `CV`. -/
theorem replacement_le_CV :
    (replacementBudgets hPF hp hMoment hμ).2 f 66 100 ≤ ((SOD).schedule.constants f).CV := by
  rw [constants_CV]
  exact le_max_right _ _

/-- The first output budget is at most `CTr`. -/
theorem output1_le_CTr :
    (outputBudgets hPF hp hMoment hμ).1 f 66 100 ≤ ((SOD).schedule.constants f).CTr := by
  rw [constants_CTr]
  exact le_max_right _ _

/-- The second output budget is at most `ROut`. -/
theorem output2_le_ROut :
    (outputBudgets hPF hp hMoment hμ).2 66 ((SOD).radius f) ≤ ((SOD).schedule.constants f).ROut := by
  rw [constants_ROut]
  exact le_max_right _ _

/-- The number of links times `phasedNegativeConstant 66`, plus `2 C₀`, is at most `A`. -/
theorem links_le_A :
    ((((SOD).schedule.plan f r).links : ℕ) : ℝ) * phasedNegativeConstant 66 +
      2 * ((SOD).schedule.constants f).C₀ ≤ ((SOD).schedule.plan f r).A := by
  rw [plan_links, plan_A]
  push_cast
  linarith

theorem one_le_C₀ : 1 ≤ ((SOD).schedule.constants f).C₀ := by
  rw [constants_C₀]
  exact le_max_left _ _

/-- The plan's `δ` is positive. -/
theorem plan_δ_pos : 0 < ((SOD).schedule.plan f r).δ := by
  have hC := one_le_C₀ hPF hp hMoment hμ f
  have hL : 0 ≤ ((SOD).schedule.constants f).Lstar := by
    rw [constants_Lstar]
    positivity
  rw [plan_δ]
  exact lt_min one_pos (div_pos r.hε (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)))

/-- The plan's `ζ` plus `phasedNegativeConstant 66` is at most `phasedNegativeConstant 66 + 1`. -/
theorem ζ_add_le :
    ((SOD).schedule.plan f r).ζ + phasedNegativeConstant 66 ≤ phasedNegativeConstant 66 + 1 := by
  have h : ((SOD).schedule.plan f r).ζ ≤ 1 := by
    rw [plan_ζ]
    exact min_le_left _ _
  linarith

/-- The first required term is at most `Kδ`. -/
theorem Kδ_ge_left :
    62*(248*(phasedNegativeConstant 66+1)/((SOD).schedule.plan f r).δ) +
        4*max ((primaryBudgets hPF hp hMoment hμ).2.2.1 f 66 100) 1/((SOD).schedule.plan f r).δ ≤
      ((SOD).schedule.plan f r).Kδ := by
  rw [plan_Kδ]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The second required term is at most `Kδ`. -/
theorem Kδ_ge_right :
    4*max ((primaryBudgets hPF hp hMoment hμ).2.2.2 f 66 100) 1/((SOD).schedule.plan f r).δ ≤
      ((SOD).schedule.plan f r).Kδ := by
  rw [plan_Kδ]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- The term `248 (phasedNegativeConstant 66 + 1)/δ` is at most `M₀`. -/
theorem M₀_ge :
    248*(phasedNegativeConstant 66+1)/((SOD).schedule.plan f r).δ ≤ ((SOD).schedule.plan f r).M₀ := by
  obtain ⟨x, y, h⟩ := plan_M₀ hPF hp hMoment hμ f r
  rw [h]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- The constant `Kδ` is nonnegative. -/
theorem Kδ_nonneg : 0 ≤ ((SOD).schedule.plan f r).Kδ := by
  rw [plan_Kδ]
  exact le_max_left _ _

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5
