/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Improvement.Core.Gauge
public import AhlbergHoffman.Strict.Improvement.Core.Defect
public import AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux

/-!
# Interpolation of the gauge inside a marked period (`found:eq-short`, `found:eq-interpolation-error`)

Source: Part V, Section 4.3. Deterministic and pathwise (every world, no probability). Two occurrences `u, u'` of a copy
in the same marked period `i` (convention of the Core: the period of an occurrence is the floor of its nominal level, so
a pause at an integer level belongs to the following period, Part V, Section 4.3; equivalently `copyCut i ≤ u < copyCut (i+1)`):
(a) `found:eq-short`: `C(u,u') = (t' - t) C_i`, `t, t'` the nominal levels of `u, u'` and `C_i = periodSlope`; the order of
`u, u'` does not matter, since the signed cost and the identity both change sign under reversal (Part V, (4.8));
(b) `found:eq-interpolation-error`: `[ψ(u) - P(u)] - [ψ_i - P(cut i)] = D(cut i, u) - (t - i) C_i`. Both follow by
unfolding `gaugeAt`, additivity of `forwardExcess` at the ordered points `copyCut i ≤ u, u'`, and `occurrenceDefect`.
The potential is taken with `toReal` on both sides, so no finiteness is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Interpolation identities inside one marked period (Part V, (4.7) and Section 4.3). -/
theorem gauge_interpolation
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) (u u' : ℝ)
    (hu : ⌊(copyWalk π c x).1.2 u⌋ = i) (hu' : ⌊(copyWalk π c x).1.2 u'⌋ = i) :
    correctedCost π c x u u' =
        ((copyWalk π c x).1.2 u' - (copyWalk π c x).1.2 u) * periodSlope π c x i ∧
      gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
          (markedGauge π c x i -
            (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal) =
        occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u -
          ((copyWalk π c x).1.2 u - i) * periodSlope π c x i := by
  exact ⟨GaugeInterpolationAux.correctedCost_eq π c x hu hu',
    GaugeInterpolationAux.gauge_error_eq π c x hu⟩

end AhlbergHoffman.Strict.Improvement
