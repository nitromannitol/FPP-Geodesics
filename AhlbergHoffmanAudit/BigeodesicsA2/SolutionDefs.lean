/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The definitions of the BigeodesicsA2 challenge

An exact copy of the definitions of the challenge (everything in it before its
theorem), with the same imports, so that every definition elaborates exactly as in the
challenge. Only this docstring differs. The solution imports this module and the library,
relates these definitions to the library's, and proves the challenge's theorem.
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

/-- Weight configurations `ω ∈ [0, ∞)^E`: a weight `ω e ≥ 0` on every edge. -/
abbrev Config : Type := Edge → ℝ≥0

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- The passage time `T(u, v)`: the infimum of the costs of the walks from `u` to `v`. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ≥0 :=
  ⨅ p : grid.Walk u v, walkCost ω p

/-- A finite geodesic: a walk whose cost is the passage time between its endpoints. -/
def IsGeodesic (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : Prop :=
  walkCost ω p = passageTime ω u v

/-! ## Bigeodesics -/

/-- The walk along a nearest-neighbour path `g`, from index `i`, of length `n`. -/
def raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    (n : ℕ) → grid.Walk (g i) (g (i + n))
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (raySegment g hg i n).concat (hg (i + n))

/-- A one-sided geodesic path: a nearest-neighbour path `g : ℕ → ℤ²` each of whose finite
segments is a finite geodesic (self-avoidance is not required here). -/
def IsRay (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k) (g (k + 1)), ∀ i n, IsGeodesic ω (raySegment g hg i n)

/-- A doubly infinite nearest-neighbour path `g : ℤ → ℤ²` each of whose finite segments is a
finite geodesic: every forward tail `k ↦ g (i + k)` of it is a one-sided geodesic path. With
`Function.Injective g` (self-avoidance) this is a bigeodesic. -/
def IsBigeodesic (ω : Config) (g : ℤ → ℤ × ℤ) : Prop :=
  ∀ i : ℤ, IsRay ω (fun k : ℕ => g (i + k))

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

/-- **The time constant** `μ(z) = inf_{n ≥ 1} E T(0, n z) / n` on `ℤ²`. -/
noncomputable def timeConstant (P : Measure Config) (z : ℤ × ℤ) : ℝ :=
  ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1)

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

end AhlbergHoffmanA2
