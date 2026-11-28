/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import AhlbergHoffman.Statements.IsGeodesic

/-!
# A2 (vi): geodesics in a box have linear length

A2 statement-surface definition. Source: AH-tex 395–398 ("there exists $L<\infty$ such that
$\P(|\geo(x,y)|\le Ln$ for all $x,y\in[-n,n]^2)=1-o(1)$"); A2-tex 97–101 (`|π|` is the number of
edges). See `docs/A2-SHAPE-SURFACE.md`.

Readings: "$1 - o(1)$" is convergence of the probabilities to `1` as `n → ∞`. `Geo(x, y)` is read
as "every geodesic simple path from `x` to `y`". Under A2 almost surely all weights are positive and
any two points are joined by exactly one geodesic, which is then a simple path (target T3,
`ae_pos_and_existsUnique_geodesic_of_assumptionA2`), so this event differs from AH's by a null set
and has the same probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (vi)**: for some `L`, with probability `1 - o(1)` every geodesic simple path between two
points of `[-n, n]²` has at most `L n` edges. -/
def HasLinearGeodesicLength (P : Measure Config) : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => P {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n →
    max |y.1| |y.2| ≤ n → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
      (p.length : ℝ) ≤ L * n}) atTop (𝓝 1)

end AhlbergHoffman.A2
