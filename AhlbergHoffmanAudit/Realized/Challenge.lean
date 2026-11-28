/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Challenge: the supporting functionals realized by geodesic rays under A1

This module states Theorem 2.6 of Ahlberg and Hoffman, *Random coalescing geodesics in first-passage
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
* **Busemann functions.** The Busemann function of a path `g` is
  `B_g(x, y) = lim_k [T(x, g_k) − T(y, g_k)]`; it is asymptotically linear to a linear functional
  `ρ` on `ℝ²` when `|B_g(0, y) − ρ(y)| / |y| → 0` as `|y| → ∞` (`BusemannLinearTo`).
* **Supporting functionals.** A linear functional `ρ` is supporting to the limit shape `B` when
  `{ρ = 1}` is a supporting line of `B` (`IsSupporting`).
  It is tangent to `B` when `{ρ = 1}` is the only supporting line of `B` at some point of `∂B`
  (`IsTangent`). The realized functionals `C(ω)` (`realized`) are the supporting functionals to
  which the Busemann function of some geodesic ray from the origin is asymptotically linear.
* **Theorem 2.6** (`ah_2_6`). There is a closed set `C` of supporting functionals, containing
  every tangent functional, such that `C(ω) = C` almost surely, and for every `ρ ∈ C`, with
  probability zero two distinct geodesic rays from the origin both have Busemann functions
  asymptotically linear to `ρ`.
* **Sharper form**, in two parts. Almost surely every supporting functional is realized
  (`realized_eq`: `C(ω)` is the set of all supporting functionals), and for every fixed
  supporting functional `ρ`, almost surely at most one geodesic ray from the origin has a Busemann
  function asymptotically linear to `ρ` (`unique_at_support`).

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

/-! ## The plane and the shape norm -/

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-- The lattice point `⌊x⌋` below a point `x` of the plane: the floor of each coordinate. -/
noncomputable def floorPt (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

/-- **The shape norm** `μ(x) = lim_{n → ∞} E T(0, ⌊n x⌋) / n` for `x ∈ ℝ²`, under the product law
of the weights. Under A1 the limit exists (`tendsto_integral_passageTime_div`), `μ` is a norm
(`shapeNorm_isNorm`), and almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`
(`shape_theorem`): the limit shape is the ball `{μ ≤ 1}`. -/
noncomputable def shapeNorm (F : Measure ℝ≥0) (x : Plane) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂weightLaw F) / n

/-! ## Busemann functions and supporting functionals -/

/-- `B` is the Busemann function of the path `g`: `B(x, y) = lim_k [T(x, g_k) − T(y, g_k)]` for
all vertices `x` and `y`, the limits existing. -/
def IsBusemann (ω : Config) (g : ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  ∀ x y, Tendsto (fun k => (passageTime ω x (g k) : ℝ) - passageTime ω y (g k)) atTop (𝓝 (B x y))

/-- The Busemann function of `g` exists and is asymptotically linear to `ρ`:
`|B(0, y) − ρ(y)| / |y| → 0` as `|y| → ∞`. -/
def BusemannLinearTo (ω : Config) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ B, IsBusemann ω g B ∧
    Tendsto (fun y : ℤ × ℤ => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)

/-- `ρ` is supporting to the ball `{μ ≤ 1}`: the line `{ρ = 1}` meets the boundary `{μ = 1}`
and the ball lies in the half-plane `{ρ ≤ 1}`. -/
def IsSupporting (μ : Plane → ℝ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ p : Plane, μ p = 1 ∧ ρ p = 1 ∧ ∀ q : Plane, μ q ≤ 1 → ρ q ≤ 1

/-- `ρ` is tangent to the ball `{μ ≤ 1}`: `{ρ = 1}` is the only supporting line of the ball at
some point of its boundary. -/
def IsTangent (μ : Plane → ℝ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ p : Plane, μ p = 1 ∧ ρ p = 1 ∧ (∀ q : Plane, μ q ≤ 1 → ρ q ≤ 1) ∧
    ∀ σ : Plane →L[ℝ] ℝ, (σ p = 1 ∧ ∀ q : Plane, μ q ≤ 1 → σ q ≤ 1) → σ = ρ

/-- The realized functionals `C(ω)`: the supporting functionals `ρ` such that the Busemann function
of some geodesic ray from `0` is asymptotically linear to `ρ`. -/
def realized (μ : Plane → ℝ) (ω : Config) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | IsSupporting μ ρ ∧ ∃ g ∈ rays ω 0, BusemannLinearTo ω g ρ}

/-! ## The theorems -/

/-- **Theorem 2.6 of Ahlberg and Hoffman.** Under A1, there is a closed set `C` of supporting
functionals of the limit shape that contains every tangent functional, such that almost surely the
realized functionals are exactly `C`, and for each `ρ ∈ C`, with probability zero two distinct
geodesic rays from the origin have Busemann functions asymptotically linear to `ρ`. The probability
is an outer measure, so the event need not be shown measurable. -/
theorem ah_2_6 (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∃ C : Set (Plane →L[ℝ] ℝ), C ⊆ {ρ | IsSupporting (shapeNorm F) ρ} ∧ IsClosed C ∧
      {ρ | IsTangent (shapeNorm F) ρ} ⊆ C ∧ (∀ᵐ ω ∂weightLaw F, realized (shapeNorm F) ω = C) ∧
      ∀ ρ ∈ C, weightLaw F {ω | ∃ g ∈ rays ω 0, ∃ h ∈ rays ω 0, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ} = 0 := by
  sorry

/-- **Every supporting functional is realized.** Under A1, almost surely the realized functionals
are all the supporting functionals of the limit shape. -/
theorem realized_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F) :
    ∀ᵐ ω ∂weightLaw F, realized (shapeNorm F) ω = {ρ | IsSupporting (shapeNorm F) ρ} := by
  sorry

/-- **Uniqueness at a supporting functional.** Under A1, for every supporting functional `ρ` of the
limit shape, almost surely at most one geodesic ray from the origin has a Busemann function
asymptotically linear to `ρ`. -/
theorem unique_at_support (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : AssumptionA1 F)
    (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting (shapeNorm F) ρ) :
    ∀ᵐ ω ∂weightLaw F, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h := by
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
