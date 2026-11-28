/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int

/-!
# Lines, occupied sites and the avoidance block test

Part IV, Theorem 1.1, Lemma 2.1 and Sections 1 and 2.1. An oriented line is a two-sided
nearest-neighbour path `q : ℤ → ℤ²` (`q₀ = o`, `q^σ_j = q_{σ j}`). For an interval `F = q[a, b]` of its
vertices and `M ≥ 0`, the block test `eq:blocktest` requires that every finite walk `P : q_i → q_j`
(`i < a ≤ b < j`) avoiding those vertices costs at least `T(q[i, j]) + M`, where `T(q[i, j])` is the
passage time of the segment of `q` from `i` to `j`.

* `lineSegmentCost ω q hq i j = T(q[i, j])`;
* `BlockTest ω q hq a b M`: `eq:blocktest` for the interval `q[a, b]`;
* `HasBlockBounds ω q hq`: the conclusion of `lem:oneblock`: for both signs `σ` and every `k ≥ 1`, some
  interval `q^σ[k, m]`, `m ≥ k`, passes the block test with `M = k`;
* `IsOccupied ω o`: some bigeodesic (an injective path all of whose finite segments are geodesic) visits
  `o` (Part IV, Section 1).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The passage time `T(q[i, j])` of the segment of the nearest-neighbour line `q` from index `i` to
index `j` (the sum of the weights of its edges `q_k q_{k+1}`, `i ≤ k < j`). -/
noncomputable def lineSegmentCost (ω : Config) (q : ℤ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (i j : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, ((ω ⟨s(q k, q (k + 1)), hq k⟩ : NNReal) : ℝ)

/-- The block test `eq:blocktest` (Part IV, Section 2.1 and (2.1)) for the vertex
interval `q[a, b]` and the bound `M`: for all `i < a ≤ b < j` (the case `a ≤ b` is the one used) and
every walk `P` from `q_i` to `q_j` avoiding the vertices `q_a, …, q_b`, `T(P) ≥ T(q[i, j]) + M`. -/
def BlockTest (ω : Config) (q : ℤ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (a b : ℤ)
    (M : ℝ) : Prop :=
  ∀ i j : ℤ, i < a → b < j → ∀ P : grid.Walk (q i) (q j),
    (∀ v ∈ P.support, v ∉ q '' Set.Icc a b) → lineSegmentCost ω q hq i j + M ≤ (walkCost ω P : ℝ)

/-- The conclusion of `lem:oneblock` for the oriented line `q` (Part IV, Lemma 2.1): for every `k ≥ 1` and both signs, some vertex interval `q^σ[k, m]` with `m ≥ k`
passes the block test with `M = k` (for `σ = -` this is the index interval `[-m, -k]`). -/
def HasBlockBounds (ω : Config) (q : ℤ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1))) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∃ m : ℕ, k ≤ m ∧ BlockTest ω q hq k m k) ∧ ∃ m : ℕ, k ≤ m ∧ BlockTest ω q hq (-(m : ℤ)) (-(k : ℤ)) k

/-- The site `o` is *occupied* (Part IV, Section 1): some bigeodesic visits
it. -/
def IsOccupied (ω : Config) (o : ℤ × ℤ) : Prop :=
  ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧ o ∈ Set.range g

end AhlbergHoffman.A2
