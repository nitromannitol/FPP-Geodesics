/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import AhlbergHoffman.Statements.UnitDir

/-!
# Directions of a semi-infinite path.

Frozen statement-surface definition. Source: AH-tex 268 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- `Dir(g)`: the points of `S¹` at which `g_k / |g_k|` accumulates as `k → ∞`. AH's wording
"limit points of the set `{v/|v| : v ∈ g}`" is read as accumulation along the path. -/
def dir (g : ℕ → ℤ × ℤ) : Set Plane :=
  {u | ‖u‖ = 1 ∧ MapClusterPt u atTop (fun k => unitDir (g k))}

end AhlbergHoffman
