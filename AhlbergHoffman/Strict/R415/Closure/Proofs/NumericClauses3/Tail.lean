/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.ChoiceConstraints
public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Basic
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Cascade
import Mathlib.Tactic

/-! # The cluster radius, the cone set and the fine constant

`H = R/2 < K/10 = 10 (R + 1)`; off the cone set `Ub` inside the annulus the gap `μ − h` is at least
`c₁` by the definition of `Ub`; `C₀ = max 1 (10 (1 + ‖φ⁻¹‖)(K + ϱ + frameStepBound φ + 1))`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
open Integrator Recipes Recipes.Access Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

theorem fine_H : ((SOD).fine f r o).H = (candidateRadius 66 (sourceCandidates p) : ℝ)/2 := rfl

theorem fine_Ub : ((SOD).fine f r o).Ub =
    {x : Plane | ((SOD).fine f r o).K/2/
        ‖(orientedFrame ((SOD).schedule.plan f r).g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ ∧
      ‖x‖ ≤ ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖*
        (2*((SOD).fine f r o).K) ∧
      μ.1 x - f.h x < ((SOD).fine f r o).c₁} := rfl

theorem fine_C₀ : ((SOD).fine f r o).C₀ =
    max 1 (10*(1+‖((orientedFrame ((SOD).schedule.plan f r).g o).symm :
      (Fin 2 → ℝ) →L[ℝ] Plane)‖)*(((SOD).fine f r o).K+((SOD).fine f r o).ϱ+
        Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)+1)) := rfl

theorem fine_H_lt : ((SOD).fine f r o).H < ((SOD).fine f r o).K / 10 := by
  rw [fine_H, fine_K]
  have : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  linarith

theorem gap_of_not_mem_Ub (x : Plane)
    (h1 : ((SOD).fine f r o).K / 2 /
      ‖(orientedFrame ((SOD).schedule.plan f r).g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖)
    (h2 : ‖x‖ ≤ ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm :
      (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * ((SOD).fine f r o).K))
    (h3 : x ∉ ((SOD).fine f r o).Ub) :
    ((SOD).fine f r o).c₁ ≤ μ.1 x - f.h x := by
  rw [fine_Ub] at h3
  by_contra hlt
  exact h3 ⟨h1, h2, lt_of_not_ge hlt⟩

theorem one_le_fine_C₀ : 1 ≤ ((SOD).fine f r o).C₀ := by
  rw [fine_C₀]
  exact le_max_left _ _

theorem fine_C₀_ge :
    4 * ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
      ((SOD).fine f r o).K ≤ ((SOD).fine f r o).C₀ := by
  have hK : 0 < ((SOD).fine f r o).K := by
    rw [fine_K]
    positivity
  have hϱ := fine_ϱ_pos hPF hp hMoment hμ f r o
  have hS := Geometry.one_le_frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o)
  have ha := norm_nonneg ((orientedFrame ((SOD).schedule.plan f r).g o).symm :
    (Fin 2 → ℝ) →L[ℝ] Plane)
  rw [fine_C₀]
  refine le_trans ?_ (le_max_right _ _)
  set a := ‖((orientedFrame ((SOD).schedule.plan f r).g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖
  set K := ((SOD).fine f r o).K
  have e1 : a * K ≤ (1 + a) * (K + ((SOD).fine f r o).ϱ +
      Geometry.frameStepBound (orientedFrame ((SOD).schedule.plan f r).g o) + 1) :=
    mul_le_mul (by linarith) (by linarith) hK.le (by linarith)
  nlinarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
