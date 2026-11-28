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
# The definitions of the Realized challenge

An exact copy of the definitions of the challenge (everything in it before its
theorems), with the same imports, so that every definition elaborates exactly as in the
challenge. Only this docstring differs. The solution imports this module and the library,
relates these definitions to the library's, and proves the challenge's theorems.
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

end AhlbergHoffmanA1
