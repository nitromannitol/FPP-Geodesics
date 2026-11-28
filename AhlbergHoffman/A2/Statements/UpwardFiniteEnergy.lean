/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import AhlbergHoffman.A2.Statements.OtherEdges

/-!
# A2 (v): upward finite energy

A2 statement-surface definition. Source: AH-tex 391–394 ("for any $e\in\lobby$ and $t>0$ such
that $\P(\omega_e>t)>0$ we have almost surely $\P(\omega_e>t \mid \{\omega_f:f\in\lobby,f\neq
e\})>0$"); A2-tex 93–96 and 115. See `docs/A2-SHAPE-SURFACE.md`.

The conditional probability is the conditional expectation of the indicator of `{ω_e > t}` given
the σ-algebra `otherEdges e` of the other weights. It is determined up to a `P`-null set, so the
almost sure inequality does not depend on the version; it agrees with the regular conditional
distribution reading of A2-tex 115.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (v)**, upward finite energy: if `P(ω_e > t) > 0` with `t > 0`, then almost surely
`P(ω_e > t | ω_f, f ≠ e) > 0`. -/
def HasUpwardFiniteEnergy (P : Measure Config) : Prop :=
  ∀ (e : Edge) (t : ℝ), 0 < t → 0 < P {ω | t < (ω e : ℝ)} →
    ∀ᵐ ω ∂P, 0 < condExp (otherEdges e) P
      ({ω' : Config | t < (ω' e : ℝ)}.indicator fun _ => (1 : ℝ)) ω

end AhlbergHoffman.A2
