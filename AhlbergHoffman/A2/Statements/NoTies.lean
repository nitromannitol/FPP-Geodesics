/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import AhlbergHoffman.Statements.WalkCost

/-!
# A2 (iv): no ties between distinct paths

A2 statement-surface definition. Source: AH-tex 387–390 ("for any two finite paths $\pi$ and
$\pi'$ that differ for at least one edge we have $\P(T(\pi)=T(\pi'))=0$"), with paths and
`T(π)` as in the footnote of AH-tex 246; A2-tex 92 ("whose edge sets differ in at least one edge").
See `docs/A2-SHAPE-SURFACE.md`.

Reading: "path" is read as a **simple** path (`IsPath`: no repeated vertex), the weaker of the two
readings of AH's footnote (walks with repeated edges would add more pairs). The endpoints of the two
paths are arbitrary. For a simple path `walkCost` is the sum of the weights of its edge set.
Trivial (one-vertex) paths are included; they add only `P(T(π) = 0) = 0` for nonempty `π`, which
already follows from the one-edge pairs and translation invariance (A2-tex 263).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (iv)**: two simple paths with different edge sets have the same cost with probability
`0`. -/
def HasNoTies (P : Measure Config) : Prop :=
  ∀ (u v u' v' : ℤ × ℤ) (p : grid.Walk u v) (q : grid.Walk u' v'), p.IsPath → q.IsPath →
    {e | e ∈ p.edges} ≠ {e | e ∈ q.edges} → P {ω | walkCost ω p = walkCost ω q} = 0

end AhlbergHoffman.A2
