/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.AtomlessAux

/-!
# Atomless weights

Fix `s ≥ 0` and `N ≥ 1`, and take `N` distinct translates `e_1, …, e_N` of an edge `e`.
Under A2 (iv), at most one `e_i` can equal `s` outside a `P`-null set, since two distinct one-edge
paths of weight `s` would tie. By stationarity, `N P(ω_e = s) ≤ 1` for all `N ≥ 1`, whence
`P(ω_e = s) = 0`. Only translation invariance and the one-edge pairs of (iv) are used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Atomless weights**: under translation invariance and no ties, every edge
weight has no atom. -/
theorem measure_weight_eq_zero {P : Measure Config} [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hties : HasNoTies P) (e : Edge) (s : ℝ≥0) :
    P {ω | ω e = s} = 0 :=
  measure_weight_eq_zero' hinv hties e s

end AhlbergHoffman.A2
