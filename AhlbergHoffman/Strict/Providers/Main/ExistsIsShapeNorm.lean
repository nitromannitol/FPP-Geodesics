/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Statements.WeightEssInf
import AhlbergHoffman.Strict.Infra.Shape.Law
import AhlbergHoffman.Strict.Infra.Shape.Theorem
import AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment

/-!
# The shape theorem in the strict-convexity range

Proof of `AhlbergHoffman.Strict.exists_isShapeNorm`. The finite `p`-th moment gives a finite
second moment of the minimum of four weights; the bound on the atom at the essential infimum and
Harris's lower bound give an atom at zero below the critical probability. Then the shape theorem
allowing atoms and ties applies.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Providers.Main.ExistsIsShapeNorm

/-- Norm existence in the full strict-convexity range, including atomic weight laws. -/
theorem exists_isShapeNorm
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ := by
  have hmin : ∫⁻ ω, (AhlbergHoffman.Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞ := by
    apply (StageA.lintegral_sq_minEdge_le_moment P F hPF p hp).trans_lt
    have hden : ENNReal.ofReal (4 * p - 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith only [hp])).ne'
    have hnum : 2 * (∫⁻ t, (t : ℝ≥0∞) ^ p ∂F) ^ 4 < ∞ :=
      ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hMoment)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hnum.ne hden⟩
  exact Shape.exists_isShapeNorm_of_iid hPF
    (Shape.measure_zero_lt_bondCriticalProb F hAtom) hmin

end AhlbergHoffman.Strict.Providers.Main.ExistsIsShapeNorm
