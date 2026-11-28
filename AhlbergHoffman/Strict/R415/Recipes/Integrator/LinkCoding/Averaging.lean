/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallLabels

/-! # Normalized offset averages preserve the increment constant

All functions use the same actual world.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem integral_abs_offset_average_le (I : Run P p S)
    (f : Fin (I.plan.phaseSize : ℕ) → I.Ω → ℝ)
    (hf : ∀ a, Integrable (f a) (I.Q F)) (B : ℝ)
    (hB : ∀ a, (∫ ω, |f a ω| ∂I.Q F) ≤ B) :
    (∫ ω, |(∑ a, f a ω) / (I.plan.phaseSize : ℝ)| ∂I.Q F) ≤ B := by
  have hm : (0 : ℝ) < I.plan.phaseSize := by positivity
  have hs : Integrable (fun ω => ∑ a, f a ω) (I.Q F) :=
    integrable_finsetSum _ fun a _ => hf a
  have ha : Integrable (fun ω => ∑ a, |f a ω|) (I.Q F) :=
    integrable_finsetSum _ fun a _ => (hf a).abs
  simp_rw [abs_div, abs_of_pos hm]
  rw [integral_div]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ ∫ ω, ∑ a, |f a ω| ∂I.Q F :=
      integral_mono hs.abs ha fun ω => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, ∫ ω, |f a ω| ∂I.Q F := integral_finsetSum _ fun a _ => (hf a).abs
    _ ≤ ∑ _a : Fin (I.plan.phaseSize : ℕ), B := Finset.sum_le_sum fun a _ => hB a
    _ = B * (I.plan.phaseSize : ℝ) := by simp only [Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [IsProbabilityMeasure F] in
theorem integrable_conditionalGauge (I : Run P p S) {Λ : Type*} (cell : I.Coord → ℤ × ℤ)
    (V : (ℤ × ℤ) → Λ → I.Ω → ℝ) (l₀ : Λ) (R : ℕ) (z : ℤ × ℤ) (l : Λ) :
    Integrable (conditionalGauge (F := F) I cell V l₀ R z l) (I.Q F) :=
  integrable_condExp.add (integrable_phaseProjection I _ _)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
