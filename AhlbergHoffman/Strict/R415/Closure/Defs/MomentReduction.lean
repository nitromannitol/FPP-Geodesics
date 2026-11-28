/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Assembly
public import AhlbergHoffman.Strict.Providers.StageA.MomentMonotone
public import AhlbergHoffman.Strict.R415.P10.Improvement.Bounds

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace AhlbergHoffman.Strict.R415.Closure

/-- Moment reduction used by the vertex deficit.
Proved from `StageA.lintegral_rpow_lt_top_of_le`. -/
theorem moment_min_two {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ}
    (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) :
    ∫⁻ t, (t : ℝ≥0∞)^(min p 2) ∂F < ∞ :=
  Providers.StageA.lintegral_rpow_lt_top_of_le F
    (zero_lt_one.trans (lt_min hp (by norm_num))).le (min_le_left p 2) hMoment

/-- The actual all-pairs deficit input at p'=min(p,2), retaining the original
moment and atom hypotheses. Instantiation of `MI.miAllPairsLower`.
No `MIAllPairsLower` statement at the possibly larger original p is asserted. -/
theorem miAllPairsLower_min_two {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
    (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ) :
    MIAllPairsLower P μ (min p 2) :=
  MI.miAllPairsLower hPF (lt_min hp (by norm_num)) (min_le_right p 2)
    (moment_min_two hp hMoment) hAtom hμ

/-- The existing initialization exponent already dominates chi(min(p,2)).
 The gauge envelope's requested exponent need not change. -/
theorem chi_min_two_le_initialization (p : ℝ) :
    chi (min p 2) ≤ P10.initializationExponent p :=
  le_max_left _ _

/-- An admissible metric exponent for the corrected statement: apply the vertex
deficit at min(p,2), leaving the run and gauge at the original p. -/
theorem gauge_metric_exponents {p γ : ℝ}
    (hγ : max (P10.initializationExponent p) (chi p) < γ) (hγ1 : γ < 1) :
    chi (min p 2) < (chi (min p 2)+γ)/2 ∧
    (chi (min p 2)+γ)/2 < γ ∧ (chi (min p 2)+γ)/2 < 1 := by
  have h := (chi_min_two_le_initialization p).trans_lt ((le_max_left _ _).trans_lt hγ)
  constructor
  · linarith
  · constructor <;> linarith

end AhlbergHoffman.Strict.R415.Closure
