/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Challenge: disjoint geodesic rays and bigeodesics in a fixed direction under A1

This module states Theorem 2.2 of Ahlberg and Hoffman, *Random coalescing geodesics in first-passage
percolation* (arXiv:1609.02447v2; theorem numbers as in the PDF), under their assumption A1,
together with a sharper form of it, using only Mathlib. Every notion the theorems use is defined
below.

* **Weights.** The nearest-neighbour edges of `ℤ²` carry independent weights with common law `F`
  on `[0, ∞)`; the law of the configuration is the product measure `weightLaw F`. The passage time
  `T(u, v)` is the infimum, over the nearest-neighbour walks from `u` to `v`, of the sum of the
  weights of their edges; a geodesic is a walk that attains it.
* **A1.** `F` has no atoms, and the minimum `min(t₁, t₂, t₃, t₄)` of four independent weights with
  law `F` (the weights of the four edges at the origin) has a finite second moment.
* **The shape norm** `μ = shapeNorm F` is the time constant
  `μ(x) = lim_{n → ∞} E T(0, ⌊n x⌋) / n`, `x ∈ ℝ²`, the floor taken coordinatewise; the limit
  shape is the ball `B = {μ ≤ 1}`.
* **Rays.** A geodesic ray is a nearest-neighbour path `g : ℕ → ℤ²` all of whose finite segments
  are geodesics, and `T_x` (`rays ω x`) is the set of geodesic rays from `x`.
  A bigeodesic is a bi-infinite nearest-neighbour path all of whose finite segments are
  geodesics.
* **Directions.** `Dir(g)` (`dir g`) is the set of unit vectors at which `g_k / |g_k|` accumulates
  as `k → ∞` (Ahlberg and Hoffman: the limit points of `{v / |v| : v ∈ g}`, read along the path).
  For a bi-infinite path, `Dir(g)` (`biDir g`) is taken as `|k| → ∞`.
* **Theorem 2.2** (`ah_2_2`). Let `u` be a unit vector at which the shape norm is differentiable
  (a direction of differentiability of `∂B`). Then (a) with probability zero there are two
  disjoint geodesic rays `g` and `h`, from any roots, with `u ∈ Dir(g)` and `u ∈ Dir(h)`; and
  (b) with probability zero there is a bigeodesic `g` with `u ∈ Dir(g)`.
* **Sharper form** (`no_disjoint_rays_no_bigeodesic`). The same two conclusions hold almost surely
  for every unit vector `u`, without the differentiability hypothesis.

The paper describes two objects by a characterization; both are written here as explicit
formulas, and companion theorems (the same in every challenge of this repository) certify them:

* The law of the configuration is the product measure `weightLaw F`. `weightLaw_iid` and
  `eq_weightLaw` state that the weights are independent with law `F` under it, and that it is the
  only such law.
* The shape norm is `shapeNorm F`. Under A1, `tendsto_integral_passageTime_div`,
  `shapeNorm_isNorm` and `shape_theorem` state that the limit defining it exists at every
  `x ∈ ℝ²`, that it is a norm on `ℝ²`, and that it is the norm of the shape theorem: almost
  surely `|T(0, z) − μ(z)| / |z| → 0` as `|z| → ∞`.

Every theorem below is left unproved here. The solution proves the same statements from the
library, and leanprover/comparator checks that the two agree, definitions included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA1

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

/-- **Assumption A1** on the common law `F` of the weights: `F` has no atoms, and the minimum of
four independent weights with law `F` (the weights of the four edges at the origin) has a finite
second moment. Independence is built into `weightLaw`. -/
def AssumptionA1 (F : Measure ℝ≥0) : Prop :=
  (∀ x : ℝ≥0, F {x} = 0) ∧
    ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(Measure.pi fun _ : Fin 4 => F) < ∞

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- The passage time `T(u, v)`: the infimum of the costs of the walks from `u` to `v`. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ≥0 :=
  ⨅ p : grid.Walk u v, walkCost ω p

/-- A geodesic: a walk whose cost is the passage time between its endpoints. -/
def IsGeodesic (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : Prop :=
  walkCost ω p = passageTime ω u v

/-! ## Geodesic rays -/

/-- The walk along a nearest-neighbour path `g`, from index `i`, of length `n`. -/
def raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    (n : ℕ) → grid.Walk (g i) (g (i + n))
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (raySegment g hg i n).concat (hg (i + n))

/-- A geodesic ray (a semi-infinite geodesic): a nearest-neighbour path `g : ℕ → ℤ²` each of
whose finite segments is a geodesic. -/
def IsRay (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k) (g (k + 1)), ∀ i n, IsGeodesic ω (raySegment g hg i n)

/-- `T_x`: the geodesic rays from `x`. -/
def rays (ω : Config) (x : ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  {g | g 0 = x ∧ IsRay ω g}

/-- A bigeodesic: a bi-infinite nearest-neighbour path `g : ℤ → ℤ²` each of whose finite segments
is a geodesic, that is, every forward tail of it is a geodesic ray. -/
def IsBigeodesic (ω : Config) (g : ℤ → ℤ × ℤ) : Prop :=
  ∀ i : ℤ, IsRay ω (fun k : ℕ => g (i + k))

/-! ## The plane and the shape norm -/

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-- The normalized point `z / |z|` (with the value `0` at `z = 0`). -/
noncomputable def unitDir (z : ℤ × ℤ) : Plane := ‖toPlane z‖⁻¹ • toPlane z

/-- `Dir(g)`: the unit vectors at which `g_k / |g_k|` accumulates as `k → ∞`. -/
def dir (g : ℕ → ℤ × ℤ) : Set Plane :=
  {u | ‖u‖ = 1 ∧ MapClusterPt u atTop (fun k => unitDir (g k))}

/-- `Dir(g)` for a bi-infinite path: the unit vectors at which `g_k / |g_k|` accumulates as
`|k| → ∞`. -/
def biDir (g : ℤ → ℤ × ℤ) : Set Plane :=
  {u | ‖u‖ = 1 ∧ MapClusterPt u cofinite (fun k => unitDir (g k))}

/-- The lattice point `⌊x⌋` below a point `x` of the plane: the floor of each coordinate. -/
noncomputable def floorPt (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

/-- **The shape norm** `μ(x) = lim_{n → ∞} E T(0, ⌊n x⌋) / n` for `x ∈ ℝ²`, under the product law
of the weights. Under A1 the limit exists (`tendsto_integral_passageTime_div`), `μ` is a norm
(`shapeNorm_isNorm`), and almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`
(`shape_theorem`): the limit shape is the ball `{μ ≤ 1}`. -/
noncomputable def shapeNorm (F : Measure ℝ≥0) (x : Plane) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n

/-! ## The theorems -/

/-- **Theorem 2.2 of Ahlberg and Hoffman.** Under A1, let `u` be a unit vector at which the shape
norm is differentiable. (a) With probability zero there are disjoint geodesic rays `g` and `h`
with `u ∈ Dir(g)` and `u ∈ Dir(h)`. (b) With probability zero there is a bigeodesic `g` with
`u ∈ Dir(g)`. The probabilities are outer measures, so the events need not be shown measurable. -/
theorem ah_2_2 (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) (u : Plane)
    (hu : ‖u‖ = 1) (hdiff : DifferentiableAt ℝ (shapeNorm F) u) :
    weightLaw F {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
        Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
      weightLaw F {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0 := by
  sorry

/-- **Theorem 2.2 of Ahlberg and Hoffman in every direction.** Under A1, for every unit vector
`u`, almost surely there are no disjoint geodesic rays `g` and `h` with `u ∈ Dir(g)` and
`u ∈ Dir(h)`, and there is no bigeodesic `g` with `u ∈ Dir(g)`. -/
theorem no_disjoint_rays_no_bigeodesic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : AssumptionA1 F) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂weightLaw F,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) := by
  sorry

/-! ## Companions: the explicit formulas are the paper's objects -/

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

/-- Under A1, the limit defining `shapeNorm F x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_integral_passageTime_div (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : AssumptionA1 F) (x : Plane) :
    Tendsto (fun n : ℕ =>
        (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n)
      atTop (𝓝 (shapeNorm F x)) := by
  sorry

/-- Under A1, the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at `0`. -/
theorem shapeNorm_isNorm (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm F x) ∧ ∀ x, ν x = 0 → x = 0 := by
  sorry

/-- **The shape theorem** under A1: almost surely `|T(0, z) − μ(z)| / |z| → 0` as `|z| → ∞`,
for the shape norm `μ`. -/
theorem shape_theorem (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∀ᵐ ω ∂weightLaw F, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm F (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  sorry

end AhlbergHoffmanA1
