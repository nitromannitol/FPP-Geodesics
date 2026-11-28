/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.LowerInfimum

/-! # Proof of `AhlbergHoffman.Strict.le_roadInfimum`, the uniform positive road bound

The proof uses the two constructed routes and the saving estimate of `AhlbergHoffman.Strict.SI`
for the full input law.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumPos

theorem le_roadInfimum
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1))) →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1))) →
          (c : EReal) ≤ roadInfimum P f g n := by
  obtain ⟨η, c, hη, hc, hbound⟩ := Roads.exists_roadInfimum_lower hPF p hp hMoment hAtom hμ f
  refine ⟨η, c, hη, hc, ?_⟩
  intro g ha hb hs
  obtain ⟨N, hN⟩ := hbound g ha hb hs
  exact ⟨N, fun n hn _ _ => hN n hn⟩

end AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumPos
