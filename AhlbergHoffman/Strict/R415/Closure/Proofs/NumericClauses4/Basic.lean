/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Tail
import Mathlib.Tactic

/-! # Elementary inequalities for the fine constants

All facts are read off the witness fields (`rfl`) and the cascade of `NumericClauses3`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
open Integrator Recipes Recipes.Access Extraction NumericClauses3

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

theorem fine_κ : ((SOD).fine f r o).κ = 1/4 := rfl

theorem fine_K_ge : 100 ≤ ((SOD).fine f r o).K := by
  rw [fine_K]
  have : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  linarith

theorem fine_σ_le_one : ((SOD).fine f r o).σ ≤ 1 := by
  rw [fine_σ]
  have h : (1 : ℝ) ≤ ((((SOD).schedule.plan f r).phaseSize : ℕ) : ℝ) := by
    exact_mod_cast ((SOD).schedule.plan f r).phaseSize.pos
  rw [div_le_one (by linarith)]
  exact h

theorem fine_ϱ_le : ((SOD).fine f r o).ϱ ≤ 1/1000 := by
  have hσ := fine_σ_le_one hPF hp hMoment hμ f r o
  rw [fine_ϱ]
  exact (min_le_right _ _).trans (by linarith)

/-- The constant `C₀` is at least `2 ‖frame⁻¹‖ (ϱ + frameStepBound)`. -/
theorem C₀_ge_ϱ_step :
    2 * ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
      (((SOD).fine f r o).ϱ + 2 * Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)) ≤
      ((SOD).fine f r o).C₀ := by
  have hK := fine_K_ge hPF hp hMoment hμ f r o
  have hϱ := fine_ϱ_pos hPF hp hMoment hμ f r o
  have hS := Geometry.one_le_frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  have ha := norm_nonneg ((orientedFrame ((SOD).schedule.plan f r).g o).symm :
    (Fin 2 → ℝ) →L[ℝ] Plane)
  rw [fine_C₀]
  refine le_trans ?_ (le_max_right _ _)
  set a := ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖
  set S := Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  set ϱ := ((SOD).fine f r o).ϱ
  set K := ((SOD).fine f r o).K
  have e1 : a * (ϱ + S) ≤ (1 + a) * (K + ϱ + S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e2 : 2 * a * (ϱ + 2 * S) ≤ 10 * (a * (ϱ + S)) := by nlinarith
  linarith

/-- The plan's `q` is at least `⌈2 K⌉ + 1`. -/
theorem ceil_add_one_le_q : ⌈2 * ((SOD).fine f r o).K⌉₊ + 1 ≤ ((SOD).schedule.plan f r).q := by
  rw [plan_q hPF hp hMoment hμ f r o]
  omega

/-- The constant `θh` is less than `1`. -/
theorem fine_θh_lt_one : ((SOD).fine f r o).θh < 1 := by
  rw [fine_θh]
  exact (min_le_left _ _).trans_lt (by norm_num)

/-- The constants satisfy `12 ϱ < K / 2`. -/
theorem twelve_ϱ_lt : 12 * ((SOD).fine f r o).ϱ < ((SOD).fine f r o).K / 2 := by
  have h1 := fine_ϱ_le hPF hp hMoment hμ f r o
  have h2 := fine_K_ge hPF hp hMoment hμ f r o
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
