/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.Upper

/-! # Proof of `AhlbergHoffman.Strict.roadInfimum_nonneg_le`, the initial road bound

The proof constructs admissible roads explicitly (`AhlbergHoffman.Strict.Roads.Upper`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumUpper

theorem roadInfimum_nonneg_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
    ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      0 ≤ roadInfimum P f g n ∧
      roadInfimum P f g n ≤
        ((C * (n : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2) : ℝ) : EReal) := by
  refine ⟨1, zero_lt_one, fun g _ _ _ => ?_⟩
  exact Roads.roadInfimum_upper_on_progression hPF hp hp₂ hMoment hAtom hμ g

end AhlbergHoffman.Strict.Providers.Interfaces.RoadInfimumUpper
