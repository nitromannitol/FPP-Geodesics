/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.A2.Shape.Spine

/-!
# Atomless and positive weights

Every edge weight has an atomless law, `P(ω_e = s) = 0`; taking `s = 0` and the union over the
countably many edges gives `ω_e > 0` for all `e` almost surely. The proofs are in
`AhlbergHoffman.A2.Shape.Spine`.

Minimal hypotheses: translation invariance and A2 (iv). The A2 form follows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Atomless and positive weights**: under translation invariance and no ties, every edge weight is
atomless, and almost surely every weight is positive. -/
theorem measure_weight_eq_zero_and_ae_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hties : HasNoTies P) :
    (∀ (e : Edge) (s : ℝ≥0), P {ω | ω e = s} = 0) ∧ ∀ᵐ ω ∂P, ∀ e : Edge, 0 < ω e :=
  by exact Spine.measure_weight_eq_zero_and_ae_pos P hinv hties

/-- **Atomless and positive weights under A2.** -/
theorem measure_weight_eq_zero_and_ae_pos_of_assumptionA2 (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ (e : Edge) (s : ℝ≥0), P {ω | ω e = s} = 0) ∧ ∀ᵐ ω ∂P, ∀ e : Edge, 0 < ω e :=
  by exact measure_weight_eq_zero_and_ae_pos P hP.ergodic.1 hP.noTies

end AhlbergHoffman.A2
