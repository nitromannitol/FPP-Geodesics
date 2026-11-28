/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.ContractionProperty
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AhlbergHoffman.Strict.Providers.StageA.StrictConvexOfContraction

/-!
# Strict convexity from the road bounds and the contraction property

The theorem is conditional on three universally quantified hypotheses, with the types of the lower
road bound, the upper road bound and the contraction property.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

variable
    (hLower : ∀
      (P : Measure Config) [IsProbabilityMeasure P]
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hPF : IsIIDWeights P F)
      (p : ℝ) (_hp : 1 < p) (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
      (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
      (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (f : FlatFace μ),
      ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 0 1) + (g.s : ℝ) • g.frame.symm (Pi.single 1 1))) →
          (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) •
            (g.frame.symm (Pi.single 1 1) + (g.s : ℝ) • g.frame.symm (Pi.single 0 1))) →
          (c : EReal) ≤ roadInfimum P f g n)
    (hUpper : ∀
      (P : Measure Config) [IsProbabilityMeasure P]
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hPF : IsIIDWeights P F)
      (p : ℝ) (_hp : 1 < p) (_hp₂ : p ≤ 2)
      (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
      (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
      (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (f : FlatFace μ),
      ∃ η : ℝ, 0 < η ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
    ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      0 ≤ roadInfimum P f g n ∧
      roadInfimum P f g n ≤
        ((C * (n : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2) : ℝ) : EReal))
    (hProd : ∀
      (P : Measure Config) [IsProbabilityMeasure P]
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
      (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
      (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
      (μ : PlaneNorm) (_hμ : IsShapeNorm P μ),
      ContractionProperty P μ)

include hLower hUpper hProd

/-- The full root, conditional on the exact road-bound and contraction-producer hypotheses. -/
theorem strictConvex_shapeNorm_of_bounds_of_contraction
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  strictConvex_of_contraction_of_bounds hLower hUpper P F hPF p hp hMoment hAtom μ hμ
    (hProd P F hPF p hp hMoment hAtom μ hμ)

end AhlbergHoffman.Strict.Providers.StageA
