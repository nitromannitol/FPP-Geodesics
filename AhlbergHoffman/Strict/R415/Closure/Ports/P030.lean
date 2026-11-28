/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
/-- Internal claim (`transition_row_mesh`) in the transport proof that transition links have the slot-link law. -/
theorem transition_row_mesh
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (I : Run P p S) (_hgeometry : I.plan.g.s=I.request.s)
    (hrows : ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)
    (side : Fin 2) (i : ℤ) (t : Fin 62) :
    let j := Improvement.transitionStart side i+1+(t : ℕ)
    ∃ q : ℤ, Improvement.transitionRow I side i j-
      ((j-i : ℤ) : ℝ)*(I.plan.g.s : ℝ)-(I.plan.g.s : ℝ)/2 =
        (q : ℝ)/(I.plan.phaseSize : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := hrows
  have hsR : (I.plan.g.s : ℝ) * ((I.plan.phaseSize : ℕ) : ℝ) = 128 * (q₀ : ℝ) := by
    exact_mod_cast hq₀
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only
  fin_cases side
  · refine ⟨q₀ * (30 + 20 * ((t : ℕ) : ℤ)), ?_⟩
    simp only [Improvement.transitionRow, Improvement.transitionRowAbs,
      Improvement.transitionStart, Recipes.Primary.slope,
      AhlbergHoffman.Strict.R415.Deterministic.Slots.incomingRow, Fin.zero_eta, Fin.isValue,
      ↓reduceIte]
    rw [eq_div_iff hm]
    push_cast
    linear_combination ((30 + 20 * ((t : ℕ) : ℝ)) / 128) * hsR
  · refine ⟨q₀ * (1250 - 20 * ((t : ℕ) : ℤ)), ?_⟩
    simp only [Improvement.transitionRow, Improvement.transitionRowAbs,
      Improvement.transitionStart, Recipes.Primary.slope,
      AhlbergHoffman.Strict.R415.Deterministic.Slots.outgoingRow, Fin.mk_one, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    rw [eq_div_iff hm]
    push_cast
    linear_combination ((1250 - 20 * ((t : ℕ) : ℝ)) / 128) * hsR

end AhlbergHoffman.Strict.R415.Closure
