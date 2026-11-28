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
import AhlbergHoffman.Strict.Providers.StageA.StrictConvexShapeNorm

/-!
# Strict convexity for atomless laws

Every singleton, including the essential infimum, has zero mass, so the bound on the atom at the
essential infimum follows from atomlessness. The theorem is conditional on the same three
hypotheses as `strictConvex_shapeNorm_of_bounds_of_contraction`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

/-- An atomless law has no atom at its essential infimum. -/
theorem measure_weightEssInf_eq_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hNoAtoms : NullSingletonClass F) :
    F {weightEssInf F} = 0 :=
  hNoAtoms.measure_singleton _

/-- In particular, an atomless law satisfies the root's numerical atom threshold. -/
theorem measure_weightEssInf_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hNoAtoms : NullSingletonClass F) :
    F {weightEssInf F} < (1 / 2 : ℝ≥0∞) := by
  rw [measure_weightEssInf_eq_zero F hNoAtoms]
  norm_num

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

/-- The atomless root, conditional on the exact road-bound and contraction-producer hypotheses. -/
theorem strictConvex_shapeNorm_of_noAtoms_of_bounds_of_contraction
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1} :=
  strictConvex_shapeNorm_of_bounds_of_contraction hLower hUpper hProd P F hPF p hp hMoment
    (measure_weightEssInf_lt_half F hNoAtoms) μ hμ

end AhlbergHoffman.Strict.Providers.StageA
