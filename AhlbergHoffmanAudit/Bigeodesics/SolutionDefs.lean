/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The definitions of the Bigeodesics challenge

An exact copy of the definitions of the challenge (everything in it before its
theorem), with the same imports, so that every definition elaborates exactly as in the
challenge. Only this docstring differs. The solution imports this module and the library,
relates these definitions to the library's, and proves the challenge's theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffmanBigeo

/-! ## The lattice, the weights and the passage time -/

/-- The nearest-neighbour graph of `ℤ²`: `x` and `y` are adjacent when one is obtained from the
other by adding `(1, 0)` or `(0, 1)`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

/-- The nearest-neighbour edges of `ℤ²`. -/
abbrev Edge : Type := grid.edgeSet

/-- Weight configurations `ω ∈ [0, ∞)^E`: a weight `ω e ≥ 0` on every edge. -/
abbrev Config : Type := Edge → ℝ≥0

/-- Under `P` the weights are independent, each with law `F`. -/
def IsIIDWeights (P : Measure Config) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge) (ω : Config) => ω e) P ∧ ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P

/-- **Assumption (A1)** on the law `P` of the configuration: the weights are independent with a
common probability law `F` on `[0, ∞)`, `F` has no atoms, and the minimum of four independent
weights with law `F` has a finite second moment, `E[min(t₁, t₂, t₃, t₄)²] < ∞`. -/
def AssumptionA1 (P : Measure Config) : Prop :=
  ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ IsIIDWeights P F ∧ (∀ x : ℝ≥0, F {x} = 0) ∧
    ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(Measure.pi fun _ : Fin 4 => F) < ∞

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

end AhlbergHoffmanBigeo
