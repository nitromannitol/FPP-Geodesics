/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Challenge: midpoint decay under A2

This module states Theorem 2.1 of Ahlberg and Hoffman, *Random coalescing geodesics in first-passage
percolation* (arXiv:1609.02447v2; theorem numbers as in the PDF), under their assumption A2,
together with results on the intersections of geodesics with straight lines, using only Mathlib.
Every notion the theorems use is defined below.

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
* **Theorem 2.1** (`midpoint_decay`). If `min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, the probability that some
  geodesic from `u_k` to `v_k` passes through the origin tends to `0`; equivalently, its supremum
  over the pairs `u, v` with `min(‖u‖_∞, ‖v‖_∞) ≥ R` tends to `0` as `R → ∞`. Under A2, almost
  surely all weights are positive and any two vertices are joined by exactly one geodesic (a
  consequence of A2, neither used nor certified here), so this event is the paper's event
  `0 ∈ Geo(u_k, v_k)` up to a null set.
* **Straight lines.** Let `Geo(0, v)` be the set of vertices of the geodesics from
  `0` to `v`, `[0, v]` the chord and `L_{0,v} = ℝ v` the line through `0` and `v`. As `|v| → ∞`:
  `E|Geo(0, v) ∩ [0, v]| = o(|v|)` (`geodesic_chord_intersection`); for every fixed `M`,
  `E|Geo(0, v) ∩ L_{0,v} ∩ [-M|v|, M|v|]²| = o(|v|)` (`geodesic_line_window_intersection`); if the
  weights are almost surely at least a constant `a₀ > 0`, `E|Geo(0, v) ∩ L_{0,v}| = o(|v|)`
  (`geodesic_line_intersection_of_lowerBound`); and `|Geo(0, v) ∩ L_{0,v}| / |v| → 0` in
  probability (`geodesic_line_intersection_tendsto_probability`). Expectations are Lebesgue
  integrals `∫⁻` of the counts, with values in `[0, ∞]`, and `|v|` is the Euclidean norm.

The shape norm is written here as an explicit formula for the paper's continuous homogeneous
extension of the time constant, and companion theorems (the same in every A2 challenge of this
repository) certify it under A2: the limit defining it exists at every `x ∈ ℝ²`
(`tendsto_timeConstant_floorPt_div`), it extends the time constant (`shapeNorm_toPlane`), it is a
norm on `ℝ²` (`shapeNorm_isNorm`), and it is the norm of the shape theorem: almost surely `|T(0, z)
− μ(z)| / |z| → 0` as `|z| → ∞` (`shape_theorem`).

The five theorems and the four companions are left unproved here (the three adjacency lemmas used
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

/-! ## The plane and the time constant -/

/-- The plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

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

/-! ## The theorems -/

/-- **Theorem 2.1 of Ahlberg and Hoffman under A2.** Under A2, if
`min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, the probability that some geodesic from `u_k` to `v_k` passes through
the origin tends to `0`; equivalently, the supremum of this probability over the pairs `u, v` with
`min(‖u‖_∞, ‖v‖_∞) ≥ R` tends to `0` as `R → ∞`. -/
theorem midpoint_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)) ∧
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  sorry

/-- **The chord.** Under A2, the expected number of vertices
of the geodesics from `0` to `v` on the chord `[0, v]` is `o(|v|)` as `|v| → ∞`. -/
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  sorry

/-- **Windows of the line.** Under A2, for every
fixed `M`, the expected number of vertices of the geodesics from `0` to `v` on the line
`L_{0,v} = ℝ v` within the box `[-M|v|, M|v|]²` is `o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  sorry

/-- **The whole line under a positive lower bound.** Under A2, if every weight is almost surely at
least a constant `a₀ > 0`, the expected number
of vertices of the geodesics from `0` to `v` on the line `L_{0,v} = ℝ v` is `o(|v|)` as
`|v| → ∞`. -/
theorem geodesic_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  sorry

/-- **The whole line, in probability.** Under A2, the number
of vertices of the geodesics from `0` to `v` on the line `L_{0,v} = ℝ v`, divided by `|v|`, tends
to `0` in probability as `|v| → ∞`: for every `ε > 0` the probability that it exceeds `ε` tends to
`0`. -/
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) := by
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
