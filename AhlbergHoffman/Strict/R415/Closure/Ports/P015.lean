/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
/-- The phased registration rounds the mesh point of the phased nominal point: both coordinates are within `1/2` (the second after adding the phase fraction `a/m`), stated for the actual phased objects, with no input record assumed. -/
theorem phasedRegistration_nearest
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) (ω : I.Ω) :
    |(phasedRegistration I a l ω).1-(Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).1| ≤ 1/2 ∧
    |(phasedRegistration I a l ω).2+Gauges.phaseFraction I a-
      (Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2| ≤ 1/2 := by
  have key (y : ℝ) : |((⌈y - 1/2⌉ : ℤ) : ℝ) - y| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (y - 1/2), Int.ceil_lt_add_one (y - 1/2)]
  simp only [phasedRegistration]
  refine ⟨key _, ?_⟩
  have h := key ((Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2 -
    Gauges.phaseFraction I a)
  have e : ((⌈(Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2 -
        Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) + Gauges.phaseFraction I a -
        (Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2 =
      ((⌈(Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2 -
        Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) -
        ((Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)).2 -
          Gauges.phaseFraction I a) := by ring
  rw [e]
  exact h

end AhlbergHoffman.Strict.R415.Closure
