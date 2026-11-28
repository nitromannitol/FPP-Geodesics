/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Set.Countable
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Challenge: the realized Busemann slopes under A2

This module states Theorem 2.6 of Ahlberg and Hoffman, *Random coalescing geodesics in first-passage
percolation* (arXiv:1609.02447v2; theorem numbers as in the PDF), under their assumption A2, in a
stronger form, together with the results on the slope set and on the realized slopes that its
statement uses, using only Mathlib. Every notion the theorems use is defined below.

* **Weights.** The nearest-neighbour edges of `ℤ²` carry weights `ω_e ≥ 0`; the law `P` of the
  configuration is any probability measure satisfying A2. The passage time `T(u, v)` is the infimum,
  over the nearest-neighbour walks from `u` to `v`, of the sum of the weights of their edges; a
  geodesic is a walk that attains it.
* **Symmetries.** The shift `θ_z` moves the configuration by `z`: `(θ_z ω)_e = ω_{e+z}`; the
  quarter turn and the reflection of `ℤ²` act on configurations in the same way.
* **A2** (`AssumptionA2`), one clause per item of the paper: `P` is invariant and ergodic under the
  shifts; (i) `P` is invariant under the quarter turn and the reflection; (ii) `E ω_e^{2+ε} < ∞` for
  some `ε > 0`; (iii) the time constant is at least `c |z|` for some `c > 0`; (iv) two simple paths
  with different edge sets tie with probability `0`; (v) upward finite energy; (vi) with probability
  `1 - o(1)`, every geodesic simple path between two points of `[-n, n]²` has at most `L n` edges;
  (vii) downward finite energy, and heavy edges along geodesics, with common constants.
* **The time constant** is `μ(z) = inf_{n ≥ 1} E T(0, n z) / n` on `ℤ²`, and **the shape norm**
  `shapeNorm P` is its continuous extension to `ℝ²`: `μ(x) = lim_{n → ∞} μ(⌊n x⌋) / n`, the floor
  taken coordinatewise. The limit shape is the ball `B = {μ ≤ 1}`.
* **Rays and directions.** A geodesic ray is a nearest-neighbour path `g : ℕ → ℤ²` all of whose
  finite segments are geodesics; `T_x` (`rays ω x`) is the set of geodesic rays from `x`. `Dir(g)`
  (`dir g`) is the set of unit vectors at which `g_k / |g_k|` accumulates as `k → ∞`. Two paths
  coalesce when they have the same tail.
* **Busemann functions.** The Busemann function of a path `g` is
  `B_g(x, y) = lim_k [T(x, g_k) − T(y, g_k)]`; it is asymptotically linear to a linear functional
  `ρ` on `ℝ²` when `|B_g(0, y) − ρ(y)| / |y| → 0` as `|y| → ∞` (`BusemannLinearTo`).
* **Supporting functionals.** A linear functional `ρ` is supporting to `B` when `{ρ = 1}` is a
  supporting line of `B` (`IsSupporting`), and tangent when it is the unique supporting line at a
  point of `∂B` (`IsTangent`); its contact arc is the set of unit vectors `x` with `μ(x) = ρ(x)`.
  The supporting functionals form a circle `𝒮`; for `p ∈ ∂B`, `I_p = {r ∈ 𝒮 : r(p) = 1}` is a
  segment, and `p` is a corner when `I_p` has more than one point.
* **The slope set** `D` (`slopeSet P`): the asymptotic slopes of the environmental coalescing
  families, that is, of the measurable families `G` such that, almost surely, `G(x)` is a geodesic
  ray from `x` for every `x ∈ ℤ²`, the family is covariant under the shifts, and all its rays
  coalesce (`IsCoalescingFamily`); the slope of a family is the functional to which the Busemann
  function of its ray from the origin is almost surely asymptotically linear, and a family with
  slope `r` is a canonical family of `r` (`IsCanonicalFamily`).
* **Orders and end intervals.** Linear functionals are ordered counterclockwise by their normals
  `(r(e₁), r(e₂))` (`SlopeCCW`). A component `J = (a, b)` of `𝒮 \ D` is presented by its endpoints
  `a ≠ b` in `D`, with no point of `D` strictly counterclockwise between them (`IsGap`); since `D`
  is a compact subset of `𝒮` with at least two points (`slopeSet_subset_isCompact_symmetric`,
  `slopeSet_supports_and_gaps`), these pairs are exactly the components of `𝒮 \ D`. The ends of rays
  are ordered counterclockwise by the points where their tails leave large boxes `[-n, n]²` for the
  last time (`EndsCCW`). For canonical families `G_a, G_b` of the endpoints, the end interval `𝒪_J`
  at a root `x` consists of the rays from `x` whose ends lie strictly counterclockwise between those
  of `G_a(x)` and `G_b(x)`.
* **`C = D`** (`realized_slopes_eq_slopeSet`). Almost surely, at every root `x`, the set `C_x` of
  slopes of the Busemann-linear geodesic rays from `x` is `D`; and no ray of an end interval `𝒪_J`
  is Busemann-linear (every `𝒪_J` is in fact almost surely empty: `gap_end_intervals_empty` in
  `AhlbergHoffmanAudit.CardinalityA2.Challenge`).
* **Realized slopes** (`realized_slopes`). In particular, for every canonical family `G`
  of a slope `r`, almost surely, at every root `x`, `G(x)` is the unique geodesic ray from `x` whose
  Busemann function is asymptotically linear to `r`. **Fixed-slope uniqueness**
  (`fixed_slope_uniqueness`) states the uniqueness half for countably many slopes on
  one almost sure event: every geodesic ray from a root `v` that is Busemann-linear to a slope `r`
  of the set is `G_r(v)`.
* **The slope set** (`slopeSet_subset_isCompact_symmetric`, `slopeSet_supports_and_gaps`,
  `coalescingFamily_slope_bijection`). `D ⊆ 𝒮` is compact and invariant under the
  quarter turn and the reflection; it contains every tangent functional and both endpoints of every
  `I_p`; every component `J` lies in the interior of `I_{p_J}` for a corner `p_J`; every
  environmental coalescing family has a slope, and two families with the same slope agree almost
  surely at every root, so `D` is the image of the slope map and the canonical family `G_r` of
  `r ∈ D` is unique up to almost sure equality.
* With `C⋆ = D` these give Theorem 2.6 of Ahlberg and Hoffman at the root `0`: `C⋆` is closed,
  contains every tangent functional, `C_0 = C⋆` almost surely, and for every `ρ ∈ C⋆`, almost
  surely at most one geodesic ray from `0` has a Busemann function asymptotically linear to `ρ`.

The shape norm is written here as an explicit formula for the paper's continuous homogeneous
extension of the time constant, and companion theorems (the same in every A2 challenge of this
repository) certify it under A2: the limit defining it exists at every `x ∈ ℝ²`
(`tendsto_timeConstant_floorPt_div`), it extends the time constant (`shapeNorm_toPlane`), it is a
norm on `ℝ²` (`shapeNorm_isNorm`), and it is the norm of the shape theorem: almost surely `|T(0, z)
− μ(z)| / |z| → 0` as `|z| → ∞` (`shape_theorem`).

The six theorems and the four companions are left unproved here (the three adjacency lemmas used
by the symmetries are proved by terms). The solution proves the same statements from the library,
and leanprover/comparator checks that the two agree, definitions included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA2

/-! ## The lattice, the weights and the passage time -/

/-- The nearest-neighbour graph of `ℤ²`: `x` and `y` are adjacent when one is obtained from the
other by adding `(1, 0)` or `(0, 1)`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

/-- The nearest-neighbour edges of `ℤ²`. -/
abbrev Edge : Type := grid.edgeSet

/-- Weight configurations: a weight `ω e ≥ 0` on every edge. -/
abbrev Config : Type := Edge → ℝ≥0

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

/-! ## The symmetries of the lattice

The adjacency proofs below are terms, so that the definitions built on them elaborate to the same
constants wherever they are copied. -/

/-- The translations of `ℤ²` preserve adjacency. -/
theorem grid_adj_add (z : ℤ × ℤ) {a b : ℤ × ℤ} (h : grid.Adj a b) :
    grid.Adj (a + z) (b + z) :=
  ⟨fun e => h.1 (add_right_cancel e),
    h.2.imp
      (Or.imp (fun e => (congrArg (· + z) e).trans (add_right_comm a (1, 0) z))
        (fun e => (congrArg (· + z) e).trans (add_right_comm a (0, 1) z)))
      (Or.imp (fun e => (congrArg (· + z) e).trans (add_right_comm b (1, 0) z))
        (fun e => (congrArg (· + z) e).trans (add_right_comm b (0, 1) z)))⟩

/-- The quarter turn `(x₁, x₂) ↦ (-x₂, x₁)` preserves adjacency. -/
theorem grid_adj_rot {a b : ℤ × ℤ} (h : grid.Adj a b) : grid.Adj (-a.2, a.1) (-b.2, b.1) :=
  ⟨fun e => h.1 (Prod.ext (congrArg Prod.snd e) (neg_inj.mp (congrArg Prod.fst e))),
    h.2.elim
      (fun h' => h'.elim
        (fun e => Or.inl (Or.inr (Prod.ext
          ((congrArg Neg.neg ((congrArg Prod.snd e).trans (add_zero a.2))).trans
            (add_zero (-a.2)).symm)
          (congrArg Prod.fst e))))
        (fun e => Or.inr (Or.inl (Prod.ext
          ((congrArg (fun t => -t + 1) (congrArg Prod.snd e)).trans
            ((congrArg (· + 1) (neg_add a.2 1)).trans (neg_add_cancel_right (-a.2) 1))).symm
          ((add_zero b.1).trans ((congrArg Prod.fst e).trans (add_zero a.1))).symm))))
      (fun h' => h'.elim
        (fun e => Or.inr (Or.inr (Prod.ext
          ((congrArg Neg.neg ((congrArg Prod.snd e).trans (add_zero b.2))).trans
            (add_zero (-b.2)).symm)
          (congrArg Prod.fst e))))
        (fun e => Or.inl (Or.inl (Prod.ext
          ((congrArg (fun t => -t + 1) (congrArg Prod.snd e)).trans
            ((congrArg (· + 1) (neg_add b.2 1)).trans (neg_add_cancel_right (-b.2) 1))).symm
          ((add_zero a.1).trans ((congrArg Prod.fst e).trans (add_zero b.1))).symm))))⟩

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)` preserves adjacency. -/
theorem grid_adj_refl {a b : ℤ × ℤ} (h : grid.Adj a b) : grid.Adj (a.1, -a.2) (b.1, -b.2) :=
  ⟨fun e => h.1 (Prod.ext (@congrArg _ _ (a.1, -a.2) (b.1, -b.2) Prod.fst e)
      (neg_inj.mp (@congrArg _ _ (a.1, -a.2) (b.1, -b.2) Prod.snd e))),
    h.2.elim
      (fun h' => h'.elim
        (fun e => Or.inl (Or.inl (Prod.ext (@congrArg _ _ b (a + (1, 0)) Prod.fst e)
          ((congrArg Neg.neg ((congrArg Prod.snd e).trans (add_zero a.2))).trans
            (add_zero (-a.2)).symm))))
        (fun e => Or.inr (Or.inr (Prod.ext
          ((add_zero b.1).trans ((congrArg Prod.fst e).trans (add_zero a.1))).symm
          ((congrArg (fun t => -t + 1) (congrArg Prod.snd e)).trans
            ((congrArg (· + 1) (neg_add a.2 1)).trans (neg_add_cancel_right (-a.2) 1))).symm))))
      (fun h' => h'.elim
        (fun e => Or.inr (Or.inl (Prod.ext (@congrArg _ _ a (b + (1, 0)) Prod.fst e)
          ((congrArg Neg.neg ((congrArg Prod.snd e).trans (add_zero b.2))).trans
            (add_zero (-b.2)).symm))))
        (fun e => Or.inl (Or.inr (Prod.ext
          ((add_zero a.1).trans ((congrArg Prod.fst e).trans (add_zero b.1))).symm
          ((congrArg (fun t => -t + 1) (congrArg Prod.snd e)).trans
            ((congrArg (· + 1) (neg_add b.2 1)).trans (neg_add_cancel_right (-b.2) 1))).symm))))⟩

/-- The translation `x ↦ x + z` of `ℤ²`, as a map of the grid. -/
def translateHom (z : ℤ × ℤ) : grid →g grid := ⟨fun x => x + z, grid_adj_add z⟩

/-- The quarter turn `(x₁, x₂) ↦ (-x₂, x₁)` of `ℤ²`, as a map of the grid. -/
def rotHom : grid →g grid := ⟨fun x => (-x.2, x.1), grid_adj_rot⟩

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)` of `ℤ²`, as a map of the grid. -/
def reflHom : grid →g grid := ⟨fun x => (x.1, -x.2), grid_adj_refl⟩

/-- The shift `θ_z` of the configuration: `(θ_z ω)_e = ω_{e+z}`. -/
def latticeShift (z : ℤ × ℤ) (ω : Config) : Config := fun e => ω ((translateHom z).mapEdgeSet e)

/-- The configuration map of the quarter turn `R`: `(R · ω)_e = ω_{R(e)}`. -/
def rotateConfig (ω : Config) : Config := fun e => ω (rotHom.mapEdgeSet e)

/-- The configuration map of the reflection `S`: `(S · ω)_e = ω_{S(e)}`. -/
def reflectConfig (ω : Config) : Config := fun e => ω (reflHom.mapEdgeSet e)

/-! ## The plane, directions and the time constant -/

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

/-- The normalized point `z / |z|` (with the value `0` at `z = 0`). -/
noncomputable def unitDir (z : ℤ × ℤ) : Plane := ‖toPlane z‖⁻¹ • toPlane z

/-- `Dir(g)`: the unit vectors at which `g_k / |g_k|` accumulates as `k → ∞`. -/
def dir (g : ℕ → ℤ × ℤ) : Set Plane :=
  {u | ‖u‖ = 1 ∧ MapClusterPt u atTop (fun k => unitDir (g k))}

/-- The lattice point `⌊x⌋` below a point `x` of the plane: the floor of each coordinate. -/
noncomputable def floorPt (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

/-- **The time constant** `μ(z) = inf_{n ≥ 1} E T(0, n z) / n` on `ℤ²`. -/
noncomputable def timeConstant (P : Measure Config) (z : ℤ × ℤ) : ℝ :=
  ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1)

/-- **The shape norm**: the continuous extension of the time constant to the plane,
`μ(x) = lim_{n → ∞} μ(⌊n x⌋) / n`. Under A2 the limit exists (`tendsto_timeConstant_floorPt_div`),
`μ` extends the time constant (`shapeNorm_toPlane`), it is a norm (`shapeNorm_isNorm`), and almost
surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞` (`shape_theorem`). -/
noncomputable def shapeNorm (P : Measure Config) (x : Plane) : ℝ :=
  limUnder atTop fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n

/-- The quarter turn `(x₁, x₂) ↦ (-x₂, x₁)` of the plane. -/
noncomputable def planeRot (x : Plane) : Plane := !₂[-x 1, x 0]

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)` of the plane. -/
noncomputable def planeRefl (x : Plane) : Plane := !₂[x 0, -x 1]

/-! ## Assumption A2 -/

/-- The σ-algebra generated by the weights `ω_f` of the edges `f ≠ e`. -/
@[instance_reducible]
def otherEdges (e : Edge) : MeasurableSpace Config :=
  ⨆ f : {f : Edge // f ≠ e}, MeasurableSpace.comap (fun ω : Config => ω f.1) inferInstance

/-- `P` is invariant under every shift `θ_z`, and every measurable set invariant under every `θ_z`
has probability `0` or `1`. -/
def IsTranslationErgodic (P : Measure Config) : Prop :=
  (∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P) ∧
    ∀ s : Set Config, MeasurableSet s → (∀ z : ℤ × ℤ, latticeShift z ⁻¹' s = s) → P s = 0 ∨ P s = 1

/-- **A2 (i)**: `P` is invariant under the quarter turn and the reflection of `ℤ²` (with the
shifts, these generate all the symmetries of `ℤ²`). -/
def IsLatticeSymmetric (P : Measure Config) : Prop :=
  MeasurePreserving rotateConfig P P ∧ MeasurePreserving reflectConfig P P

/-- **A2 (ii)**: for some `ε > 0`, every edge weight has a finite moment of order `2 + ε`. -/
def HasMomentTwoPlus (P : Measure Config) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ e : Edge, ∫⁻ ω, (ω e : ℝ≥0∞) ^ (2 + ε) ∂P < ∞

/-- **A2 (iii)**: `c |z| ≤ μ(z)` on `ℤ²` for some `c > 0` (the limit shape is bounded). -/
def IsShapeBounded (P : Measure Config) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ × ℤ, c * ‖toPlane z‖ ≤ timeConstant P z

/-- **A2 (iv)**: two simple paths with different edge sets have the same cost with probability
`0`. The paper states this for all finite paths; this reading, for simple paths, is weaker. -/
def HasNoTies (P : Measure Config) : Prop :=
  ∀ (u v u' v' : ℤ × ℤ) (p : grid.Walk u v) (q : grid.Walk u' v'), p.IsPath → q.IsPath →
    {e | e ∈ p.edges} ≠ {e | e ∈ q.edges} → P {ω | walkCost ω p = walkCost ω q} = 0

/-- **A2 (v)**, upward finite energy: if `P(ω_e > t) > 0` with `t > 0`, then almost surely
`P(ω_e > t | ω_f, f ≠ e) > 0`. -/
def HasUpwardFiniteEnergy (P : Measure Config) : Prop :=
  ∀ (e : Edge) (t : ℝ), 0 < t → 0 < P {ω | t < (ω e : ℝ)} →
    ∀ᵐ ω ∂P, 0 < condExp (otherEdges e) P
      ({ω' : Config | t < (ω' e : ℝ)}.indicator fun _ => (1 : ℝ)) ω

/-- **A2 (vi)**: for some `L`, with probability `1 - o(1)` every geodesic simple path between two
points of `[-n, n]²` has at most `L n` edges. -/
def HasLinearGeodesicLength (P : Measure Config) : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => P {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n →
    max |y.1| |y.2| ≤ n → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
      (p.length : ℝ) ≤ L * n}) atTop (𝓝 1)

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

/-- **Assumption A2** of Ahlberg and Hoffman, one conjunct per clause: ergodicity under the shifts,
then the items (i)–(vii). -/
def AssumptionA2 (P : Measure Config) : Prop :=
  IsTranslationErgodic P ∧ IsLatticeSymmetric P ∧ HasMomentTwoPlus P ∧ IsShapeBounded P ∧
    HasNoTies P ∧ HasUpwardFiniteEnergy P ∧ HasLinearGeodesicLength P ∧ HasDownwardFiniteEnergy P

/-! ## Busemann functions, supporting functionals and the slope set -/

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

/-- `ρ` is tangent to the ball `{μ ≤ 1}`: the line `{ρ = 1}` is the unique supporting line of the
ball at some point of the boundary `{μ = 1}`. -/
def IsTangent (μ : Plane → ℝ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ p : Plane, μ p = 1 ∧ ρ p = 1 ∧ (∀ q : Plane, μ q ≤ 1 → ρ q ≤ 1) ∧
    ∀ σ : Plane →L[ℝ] ℝ, (σ p = 1 ∧ ∀ q : Plane, μ q ≤ 1 → σ q ≤ 1) → σ = ρ

/-- The contact arc of `ρ`: the unit vectors `x` with `μ(x) = ρ(x)`. -/
def contactArc (μ : Plane → ℝ) (ρ : Plane →L[ℝ] ℝ) : Set Plane :=
  {x | ‖x‖ = 1 ∧ μ x = ρ x}

/-- Two paths *coalesce*: they have the same tail, `g (i + k) = h (j + k)` for some `i, j` and all
`k`. -/
def Coalesce (g h : ℕ → ℤ × ℤ) : Prop :=
  ∃ i j : ℕ, ∀ k : ℕ, g (i + k) = h (j + k)

/-- An *environmental coalescing family*: a measurable map `ω ↦ (G ω x)_{x ∈ ℤ²}` of the weights
alone such that, almost surely, `G ω x` is a geodesic ray from `x` for every `x`, the family is
covariant under the shifts (`G (θ_z ω) x = G ω (x + z) - z`), and all the rays `G ω x` coalesce. -/
def IsCoalescingFamily (P : Measure Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  Measurable G ∧
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x ∈ rays ω x) ∧
    (∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) ∧
    ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Coalesce (G ω x) (G ω y)

/-- An environmental coalescing family with asymptotic slope `r`: almost surely the Busemann
function of its ray from the origin is asymptotically linear to `r`. -/
def IsCanonicalFamily (P : Measure Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (r : Plane →L[ℝ] ℝ) : Prop :=
  IsCoalescingFamily P G ∧ ∀ᵐ ω ∂P, BusemannLinearTo ω (G ω 0) r

/-- The *slope set* `D`: the asymptotic slopes of the environmental coalescing families. -/
def slopeSet (P : Measure Config) : Set (Plane →L[ℝ] ℝ) :=
  {r | ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r}

/-! ## Counterclockwise orders and the components of `𝒮 \ D` -/

/-- The nonzero complex numbers `z₁, z₂, z₃` are in strict counterclockwise cyclic order around
`0`: their arguments, taken in `(-π, π]`, increase cyclically. -/
def ArgCCW (z₁ z₂ z₃ : ℂ) : Prop :=
  z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₃ ≠ 0 ∧
    ((z₁.arg < z₂.arg ∧ z₂.arg < z₃.arg) ∨ (z₂.arg < z₃.arg ∧ z₃.arg < z₁.arg) ∨
      (z₃.arg < z₁.arg ∧ z₁.arg < z₂.arg))

/-- The counterclockwise order of linear functionals by their normals: `r₂` lies strictly
counterclockwise between `r₁` and `r₃` when the normals `n_r = (r(e₁), r(e₂))` do. The normal of a
supporting functional `r` is the outward normal of its supporting line `{r = 1}`. -/
def SlopeCCW (r₁ r₂ r₃ : Plane →L[ℝ] ℝ) : Prop :=
  ArgCCW ⟨r₁ (toPlane (1, 0)), r₁ (toPlane (0, 1))⟩ ⟨r₂ (toPlane (1, 0)), r₂ (toPlane (0, 1))⟩
    ⟨r₃ (toPlane (1, 0)), r₃ (toPlane (0, 1))⟩

/-- `J = (a, b)` is a *component* of the complement of `D` in the circle of supporting
functionals: `a ≠ b` lie in `D` and no point of `D` lies strictly counterclockwise between `a` and
`b`; `J` is the open counterclockwise arc from `a` to `b`. -/
def IsGap (D : Set (Plane →L[ℝ] ℝ)) (a b : Plane →L[ℝ] ℝ) : Prop :=
  a ∈ D ∧ b ∈ D ∧ a ≠ b ∧ ∀ r ∈ D, ¬ SlopeCCW a r b

/-- `k` is the last index at which the path `g` lies in the box `K_n = [-n, n]² ∩ ℤ²`: `g k ∈ K_n`
and `g j ∉ K_n` for every `j > k`. -/
def IsLastVisit (g : ℕ → ℤ × ℤ) (n k : ℕ) : Prop :=
  max |(g k).1| |(g k).2| ≤ (n : ℤ) ∧ ∀ j : ℕ, k < j → (n : ℤ) < max |(g j).1| |(g j).2|

/-- The ends of the paths `g₁, g₂, g₃` are in strict counterclockwise cyclic order: for all large
`n`, the last visits of the three paths to the box `K_n` exist, and the points where they occur
(points of `∂K_n` for nearest-neighbour paths) are in strict counterclockwise cyclic order around
`0`. -/
def EndsCCW (g₁ g₂ g₃ : ℕ → ℤ × ℤ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ k₁ k₂ k₃ : ℕ, IsLastVisit g₁ n k₁ ∧ IsLastVisit g₂ n k₂ ∧
    IsLastVisit g₃ n k₃ ∧
      ArgCCW ⟨((g₁ k₁).1 : ℝ), ((g₁ k₁).2 : ℝ)⟩ ⟨((g₂ k₂).1 : ℝ), ((g₂ k₂).2 : ℝ)⟩
        ⟨((g₃ k₃).1 : ℝ), ((g₃ k₃).2 : ℝ)⟩

/-! ## The theorems -/

/-- **`C = D`, the core of Theorem 2.6 of Ahlberg and Hoffman under A2.** Under A2,
almost surely, at every root `x`, the slopes of the Busemann-linear geodesic rays from `x` form
exactly the slope set `D`; and for canonical families `G_a, G_b` at the endpoints of the components
`J = (a, b)` of `𝒮 \ D`, almost surely no geodesic ray from any root `x` whose end lies strictly
counterclockwise between those of `G_a(x)` and `G_b(x)` (a ray of `𝒪_J`) is Busemann-linear. -/
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r := by
  sorry

/-- **Realized slopes.** Under A2 there is a deterministic
compact set `C` with `D ⊆ C ⊆ 𝒮` such that almost surely the slopes of the Busemann-linear rays
from every root form `C`; for each component `J = (a, b)` of `𝒮 \ D`, either no ray of `𝒪_J` is
Busemann-linear or all of them are linear to one deterministic `r_J` strictly between `a` and `b`;
each point of `C \ D` lies in a component `J`, is the only point of `C` there, and is isolated in
`C`; and for every canonical family `G` with slope `r`, almost surely, at every root `x`, `G(x)` is
Busemann-linear to `r` and is the only geodesic ray from `x` that is. -/
theorem realized_slopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting (shapeNorm P) r} ∧
      IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
        ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting (shapeNorm P) rJ ∧ SlopeCCW a rJ b ∧
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
            ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
              BusemannLinearTo ω g rJ) ∧
      (∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r) ∧
      ∀ (r : Plane →L[ℝ] ℝ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G ω x) r ∧
          ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = G ω x := by
  sorry

/-- **Fixed-slope uniqueness.** Under A2, for a countable set
`S` of slopes with canonical families `G_r` (`r ∈ S`), almost surely every geodesic ray `g` from
any root `v` that is Busemann-linear to some `r ∈ S` is `G_r(v)`. -/
theorem fixed_slope_uniqueness (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v := by
  sorry

/-- **The slope set is compact and symmetric.**
Under A2, the slope set `D` consists of supporting functionals, is compact, and is invariant under
the quarter turn and the reflection of the plane. -/
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    slopeSet P ⊆ {r | IsSupporting (shapeNorm P) r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) := by
  sorry

/-- **Tangent functionals and corners.** Under A2, `D`
contains every tangent functional and, for every `p` with `μ(p) = 1`, both endpoints (the extreme
points) of the segment `I_p = {r ∈ 𝒮 : r(p) = 1}`; and every component `J = (a, b)` of `𝒮 \ D`
lies in the interior of `I_{p_J}` for a corner `p_J` (a boundary point with more than one supporting
functional). -/
theorem slopeSet_supports_and_gaps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ ρ : Plane →L[ℝ] ℝ, IsTangent (shapeNorm P) ρ → ρ ∈ slopeSet P) ∧
    (∀ p : Plane, shapeNorm P p = 1 →
      {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.extremePoints ℝ ⊆
        slopeSet P) ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∃ p : Plane, shapeNorm P p = 1 ∧
      {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting (shapeNorm P) r → SlopeCCW a r b →
        r ∈ {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1} \
          {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.extremePoints ℝ := by
  sorry

/-- **Coalescing families and their slopes.** Under A2,
every environmental coalescing family has an asymptotic slope; two families with the same slope
agree almost surely at every root; and every family `G` with slope `r` has, almost surely,
directions in the contact arc of `r` and finitely many ancestors at every vertex, and a
deterministic common direction set, a nonempty compact connected subset of the contact arc. -/
theorem coalescingFamily_slope_bijection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingFamily P G →
      ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r) ∧
    (∀ (G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      IsCanonicalFamily P H r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x) ∧
    ∀ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc (shapeNorm P) r) ∧
      (∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, {x : ℤ × ℤ | ∃ k : ℕ, G ω x k = y}.Finite) ∧
      ∃ K ⊆ contactArc (shapeNorm P) r, IsCompact K ∧ IsConnected K ∧
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K := by
  sorry

/-! ## Companions: the explicit formula is the paper's shape norm -/

/-- Under A2, the limit defining `shapeNorm P x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_timeConstant_floorPt_div (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : Plane) :
    Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
      (𝓝 (shapeNorm P x)) := by
  sorry

/-- Under A2, the shape norm extends the time constant: `μ(z) = inf_{n ≥ 1} E T(0, n z) / n` for
`z ∈ ℤ²`. -/
theorem shapeNorm_toPlane (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (z : ℤ × ℤ) : shapeNorm P (toPlane z) = timeConstant P z := by
  sorry

/-- Under A2, the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at `0`. -/
theorem shapeNorm_isNorm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm P x) ∧ ∀ x, ν x = 0 → x = 0 := by
  sorry

/-- **The shape theorem** under A2: almost surely `|T(0, z) − μ(z)| / |z| → 0` as `|z| → ∞`,
for the shape norm `μ`. -/
theorem shape_theorem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm P (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  sorry

end AhlbergHoffmanA2
