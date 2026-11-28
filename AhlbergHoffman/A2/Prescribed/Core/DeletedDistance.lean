/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Basic.ENNReal.Basic

/-!
# Passage time with deleted edges

Part III, Section 2: `T^{∖E(W)}(v, z)` is the infimum of the passage times of the
walks from `v` to `z` that use no edge of `E(W)`; an empty infimum is infinite.

* `deletedPassageTime ω E v z`, with values in `ℝ≥0∞` (`⊤` when no walk avoids `E`).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `T^{∖E}(v, z)` (Part III, Section 2): the infimum of `T(π)` over walks `π` from `v` to
`z` none of whose edges lies in `E`; `⊤` if there is no such walk. -/
noncomputable def deletedPassageTime (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) (v z : ℤ × ℤ) : ENNReal :=
  ⨅ (p : grid.Walk v z) (_ : ∀ e ∈ p.edges, e ∉ E), ((walkCost ω p : NNReal) : ENNReal)

/-- Every walk avoiding `E` bounds the deleted passage time by its cost. -/
theorem deletedPassageTime_le_walkCost (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) {v z : ℤ × ℤ}
    (p : grid.Walk v z) (hp : ∀ e ∈ p.edges, e ∉ E) :
    deletedPassageTime ω E v z ≤ ((walkCost ω p : NNReal) : ENNReal) :=
  iInf₂_le (f := fun (p : grid.Walk v z) (_ : ∀ e ∈ p.edges, e ∉ E) =>
    ((walkCost ω p : NNReal) : ENNReal)) p hp

/-- If some walk avoids `E`, the deleted passage time is finite. -/
theorem deletedPassageTime_lt_top (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) {v z : ℤ × ℤ}
    (p : grid.Walk v z) (hp : ∀ e ∈ p.edges, e ∉ E) : deletedPassageTime ω E v z < ⊤ :=
  (deletedPassageTime_le_walkCost ω E p hp).trans_lt ENNReal.coe_lt_top

/-- Deleting edges does not decrease the passage time. -/
theorem deletedPassageTime_mono (ω : Config) {E E' : Set (Sym2 (ℤ × ℤ))} (h : E ⊆ E')
    (v z : ℤ × ℤ) : deletedPassageTime ω E v z ≤ deletedPassageTime ω E' v z :=
  le_iInf₂ fun p hp => deletedPassageTime_le_walkCost ω E p fun e he heE => hp e he (h heE)

/-- Deleting edges can only increase the passage time above `T`. -/
theorem passageTime_le_deletedPassageTime (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) (v z : ℤ × ℤ) :
    ((passageTime ω v z : NNReal) : ENNReal) ≤ deletedPassageTime ω E v z :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) p)

/-- The deleted passage time from a vertex to itself is zero (the trivial walk has no edges). -/
@[simp] theorem deletedPassageTime_self (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) (v : ℤ × ℤ) :
    deletedPassageTime ω E v v = 0 := by
  refine le_antisymm ?_ zero_le
  refine (deletedPassageTime_le_walkCost ω E (SimpleGraph.Walk.nil : grid.Walk v v) (by simp)).trans ?_
  simp [walkCost]

/-- With no deleted edges the deleted passage time is the passage time. -/
theorem deletedPassageTime_empty (ω : Config) (v z : ℤ × ℤ) :
    deletedPassageTime ω ∅ v z = ((passageTime ω v z : NNReal) : ENNReal) := by
  have hconn : grid.Connected := by
    have : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
    rw [this]
    exact Planar.squareLattice_connected
  have : Nonempty (grid.Walk v z) := hconn.preconnected v z
  simp [deletedPassageTime, passageTime, ENNReal.coe_iInf]

end AhlbergHoffman.A2
