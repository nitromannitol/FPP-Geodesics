/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The definitions of the StrictConvexity challenge

An exact copy of the definitions of the challenge (everything in it before its
theorems), with the same imports, so that every definition elaborates exactly as in the
challenge. Only this docstring differs. The solution imports this module and the library,
relates these definitions to the library's, and proves the challenge's theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanStrict

/-! ## The lattice, the weights and the passage time -/

/-- The nearest-neighbour graph of `ℤ²`: `x` and `y` are adjacent when one is obtained from the
other by adding `(1, 0)` or `(0, 1)`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

/-- The nearest-neighbour edges of `ℤ²`. -/
abbrev Edge : Type := grid.edgeSet

/-- Weight configurations: a weight `ω e ≥ 0` on every edge. -/
abbrev Config : Type := Edge → ℝ≥0

/-- The law of the configuration: the weights are independent, each with law `F` (the product
measure; see `weightLaw_iid` and `eq_weightLaw`). -/
noncomputable def weightLaw (F : Measure ℝ≥0) : Measure Config :=
  Measure.infinitePi fun _ : Edge => F

/-- The essential infimum `a₀` of the law `F` of a weight: the supremum of the `a` with
`F [0, a) = 0`. For a probability law `F` it is the least point of the support of `F`
(`weightEssInf_spec`). -/
noncomputable def weightEssInf (F : Measure ℝ≥0) : ℝ≥0 :=
  sSup {a : ℝ≥0 | F (Iio a) = 0}

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- The passage time `T(u, v)`: the infimum of the costs of the walks from `u` to `v`. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ≥0 :=
  ⨅ p : grid.Walk u v, walkCost ω p

/-! ## The plane and the shape norm -/

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-- The lattice point `⌊x⌋` below a point `x` of the plane: the floor of each coordinate. -/
noncomputable def floorPt (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

/-- **The shape norm** `μ(x) = lim_{n → ∞} E T(0, ⌊n x⌋) / n` for `x ∈ ℝ²`, under the product law
of the weights. Under (H_p) and (H_0) the limit exists (`tendsto_integral_passageTime_div`), `μ` is
a norm (`shapeNorm_isNorm`), and almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`
(`shape_theorem`): the limit shape is the ball `{μ ≤ 1}`. -/
noncomputable def shapeNorm (F : Measure ℝ≥0) (x : Plane) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n

end AhlbergHoffmanStrict
