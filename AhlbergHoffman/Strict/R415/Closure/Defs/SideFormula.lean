/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Integrator.OwnerInputs

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
  [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- Expand the already defined numeric side conditions into formulas.
This only unfolds definitions, with no new assumption. -/
theorem side_iff_formula (I : Run P p S) : Improvement.Side I ↔
    (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
    Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
    (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
      PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
    ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
    ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ) = 128*q) := by
  constructor
  · intro h
    exact ⟨h.two_links,h.geometry_s,h.phase_divisor,
      ⟨h.local_side.plan.radius,h.local_side.plan.coefficient,
        h.local_side.divisible,h.local_side.large⟩,h.fine,h.rows⟩
  · rintro ⟨h1,h2,h3,⟨h4,h5,h6,h7⟩,h8,h9⟩
    exact ⟨h1,h2,h3,⟨⟨h4,h5⟩,h6,h7⟩,h8,h9⟩

end AhlbergHoffman.Strict.R415.Closure
