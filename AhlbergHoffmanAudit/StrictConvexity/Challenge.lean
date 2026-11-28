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
# Challenge: strict convexity of the limit shape

This module states the strict convexity theorem proved in this repository, using only Mathlib.
Every notion the theorems use is defined below.

* **Weights.** The nearest-neighbour edges of `ℤ²` carry independent weights with common law `F`
  on `[0, ∞)`; the law of the configuration is the product measure `weightLaw F`. The passage time
  `T(u, v)` is the infimum, over the nearest-neighbour walks from `u` to `v`, of the sum of the
  weights of their edges.
* **Hypotheses.** (H_p) `E τ^p < ∞` for some `p > 1`, where `τ` has law `F`; (H_0) the atom of `F`
  at its essential infimum `a₀ = weightEssInf F` (the least point of the support of `F`) has mass
  less than `1/2`. (`1/2` is the critical probability of bond percolation on `ℤ²`, a textbook fact
  that is neither used nor certified here.) Atoms are allowed
  anywhere else, and so are zero weights: for `a₀ = 0`, (H_0) is the condition `F {0} < 1/2` of
  the shape theorem.
* **The shape norm** `μ = shapeNorm F` is the time constant
  `μ(x) = lim_{n → ∞} E T(0, ⌊n x⌋) / n`, `x ∈ ℝ²`, the floor taken coordinatewise; the limit
  shape is the ball `B = {μ ≤ 1}`.
* **The theorem** (`strictConvex_shapeNorm`). Under (H_p) and (H_0), `B` is strictly convex: for
  distinct `x, y ∈ B` and `t ∈ (0, 1)`, the point `(1 - t) x + t y` lies in the interior of `B`.
  `strictConvex_shapeNorm_of_noAtoms` is the case of a law without atoms, where (H_0) holds
  trivially.

Two objects are described by a characterization; both are written here as explicit formulas, and
companion theorems certify them:

* The law of the configuration is the product measure `weightLaw F`. `weightLaw_iid` and
  `eq_weightLaw` state that the weights are independent with law `F` under it, and that it is the
  only such law.
* The shape norm is `shapeNorm F`. Under (H_p) and (H_0), `tendsto_integral_passageTime_div`,
  `shapeNorm_isNorm` and `shape_theorem` state that the limit defining it exists at every
  `x ∈ ℝ²`, that it is a norm on `ℝ²`, and that it is the norm of the shape theorem: almost
  surely `|T(0, z) − μ(z)| / |z| → 0` as `|z| → ∞`.

The essential infimum is written by its usual formula, `a₀ = sup {a : F [0, a) = 0}`;
`weightEssInf_spec` states that `a₀` is the least point of the support of `F`.

Every theorem below is left unproved here. The solution proves the same statements from the
library, and leanprover/comparator checks that the two agree, definitions included.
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

/-! ## The theorems -/

/-- **Theorem 1 (strict convexity of the limit shape).** If `E τ^p < ∞` for some `p > 1` and the
atom of `F` at its essential infimum has mass less than `1/2`, the limit shape `{μ ≤ 1}` is
strictly convex. -/
theorem strictConvex_shapeNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    StrictConvex ℝ {x : Plane | shapeNorm F x ≤ 1} := by
  sorry

/-- **Theorem 1 for a law without atoms.** If `F` has no atoms and `E τ^p < ∞` for some `p > 1`,
the limit shape `{μ ≤ 1}` is strictly convex. -/
theorem strictConvex_shapeNorm_of_noAtoms (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    StrictConvex ℝ {x : Plane | shapeNorm F x ≤ 1} := by
  sorry

/-! ## Companions: the explicit formulas are the intended objects -/

/-- Under `weightLaw F` the weights are independent, each with law `F`. -/
theorem weightLaw_iid (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    iIndepFun (fun (e : Edge) (ω : Config) => ω e) (weightLaw F) ∧
      ∀ e : Edge, HasLaw (fun ω : Config => ω e) F (weightLaw F) := by
  sorry

/-- `weightLaw F` is the only law of the configuration under which the weights are independent,
each with law `F`. -/
theorem eq_weightLaw {F : Measure ℝ≥0} {P : Measure Config}
    (hind : iIndepFun (fun (e : Edge) (ω : Config) => ω e) P)
    (hlaw : ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P) :
    P = weightLaw F := by
  sorry

/-- The essential infimum `a₀` is the least point of the support of `F`: `F` gives no mass to
`[0, a₀)`, and positive mass to `[0, a)` for every `a > a₀`. -/
theorem weightEssInf_spec (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    F (Iio (weightEssInf F)) = 0 ∧ ∀ a : ℝ≥0, weightEssInf F < a → F (Iio a) ≠ 0 := by
  sorry

/-- Under (H_p) and (H_0), the limit defining `shapeNorm F x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_integral_passageTime_div (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) (x : Plane) :
    Tendsto (fun n : ℕ =>
        (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n)
      atTop (𝓝 (shapeNorm F x)) := by
  sorry

/-- Under (H_p) and (H_0), the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at
`0`. -/
theorem shapeNorm_isNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm F x) ∧ ∀ x, ν x = 0 → x = 0 := by
  sorry

/-- **The shape theorem** under (H_p) and (H_0): almost surely `|T(0, z) − μ(z)| / |z| → 0` as
`|z| → ∞`, for the shape norm `μ`. -/
theorem shape_theorem (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < 1 / 2) :
    ∀ᵐ ω ∂weightLaw F, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm F (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  sorry

end AhlbergHoffmanStrict
