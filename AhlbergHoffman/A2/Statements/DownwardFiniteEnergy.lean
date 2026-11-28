/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import AhlbergHoffman.A2.Statements.OtherEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import AhlbergHoffman.Statements.IsGeodesic

/-!
# A2 (vii): uniform downward finite energy and heavy edges along geodesics

A2 statement-surface definition. Source: AH-tex 399–411 ("there exists $t,\delta,\gamma>0$ such
that (a) for any edge $e$ we have almost surely $\P(\omega_e<t-\delta \mid
\{\omega_f:f\in\lobby,f\neq e\})>\delta$; (b) with probability $1-o(1)$ we have for all
$x\in\partial[-n,n]^2$ and $y\in\partial[-2n,2n]^2$, $|\{e\in\geo(x,y):\omega_e>t\}|>\gamma
|\geo(x,y)|$"); A2-tex 102–112 ("common constants"). See `docs/A2-SHAPE-SURFACE.md`.

Readings: the constants `t, δ, γ` are common to (a) and (b). The conditional probability in (a) is
the conditional expectation of an indicator given `otherEdges e` (as in (v)). In (b), "$1 - o(1)$"
is convergence of the probabilities to `1`; `∂[-n, n]²` is the set of lattice points of sup norm
exactly `n`; `Geo(x, y)` is read as "every geodesic simple path from `x` to `y`" (as in (vi)); the
edges of a simple path are its darts, each edge once.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (vii)**: for common `t, δ, γ > 0`, (a) almost surely `P(ω_e < t - δ | ω_f, f ≠ e) > δ`
for every edge `e`; (b) with probability `1 - o(1)`, every geodesic simple path from a point of
`∂[-n, n]²` to a point of `∂[-2n, 2n]²` has more than `γ` times its length edges of weight `> t`. -/
def HasDownwardFiniteEnergy (P : Measure Config) : Prop :=
  ∃ t δ γ : ℝ, 0 < t ∧ 0 < δ ∧ 0 < γ ∧
    (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
    Tendsto (fun n : ℕ => P {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| = n →
      max |y.1| |y.2| = 2 * n → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)})
      atTop (𝓝 1)

end AhlbergHoffman.A2
