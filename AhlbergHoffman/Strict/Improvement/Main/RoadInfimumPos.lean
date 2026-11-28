/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Obligations.NoFlatFace
public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum

/-!
# Provider of `le_roadInfimum` (DERIVE, vacuous)

The statement takes `(f : FlatFace μ)`, refuted by `noFlatFace` (referee SS-02; ROOTS.md #12). Statement exactly the
frozen `le_roadInfimum`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict.Improvement.Main

/-- The frozen positive lower bound on the road infimum holds vacuously. -/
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
          (c : EReal) ≤ roadInfimum P f g n :=
  (noFlatFace P F hPF p hp hMoment hAtom μ hμ f).elim

end AhlbergHoffman.Strict.Improvement.Main
