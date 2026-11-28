/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.MomentsAux

/-!
# Moments of passage times and vertex weights

By A2 (ii), `p := 2 + ε > 2` satisfies `‖ω_e‖_p < ∞`, so
`T(0, q) ≤ ∑_{e ∈ π_{0,q}} ω_e ∈ L^p(P) ⊂ L^1(P)`; and `f(ω) := ∑_{e ∋ 0} ω_e ∈ L^p(P)`.

* every passage time is integrable (bound by the cost of one fixed path);
* `f_0 = vertexWeight · 0 ∈ L^q` for some `q > 2` (Minkowski over the four edges).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {P : Measure Config}

/-- **Integrable passage times.** -/
theorem integrable_passageTime_of_moment [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P)
    (x y : ℤ × ℤ) : Integrable (fun ω => (passageTime ω x y : ℝ)) P :=
  integrable_passageTime_of_moment' hm x y

/-- **The vertex weight has a moment of order `> 2`.** -/
theorem exists_memLp_vertexWeight [IsProbabilityMeasure P] (hm : HasMomentTwoPlus P) :
    ∃ q : ℝ, 2 < q ∧ MemLp (fun ω => vertexWeight ω 0) (ENNReal.ofReal q) P :=
  exists_memLp_vertexWeight' hm

end AhlbergHoffman.A2
