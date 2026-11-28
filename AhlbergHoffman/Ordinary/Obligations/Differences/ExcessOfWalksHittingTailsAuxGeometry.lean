/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Walks through a vertex: lower bounds for the passage time

A walk through a vertex `h` costs at least `T(p, h) + T(h, z)` (split it at `h`), and a real number which bounds
the cost of every walk from `p` to `z` from below bounds `T(p, z)` from below (the grid is connected, so such walks
exist).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.ExcessOfWalksHittingTailsAux

open AhlbergHoffman

theorem grid_connected : grid.Connected := by
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm]
  exact Planar.squareLattice_connected

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]

theorem passageTime_le_walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    passageTime ω u v ≤ walkCost ω p :=
  ciInf_le (OrderBot.bddBelow _) p

/-- A walk through `h` costs at least `T(p, h) + T(h, z)`. -/
theorem passageTime_add_le_walkCost_of_mem_support (ω : Config) {p z h : ℤ × ℤ} (W : grid.Walk p z)
    (hh : h ∈ W.support) : passageTime ω p h + passageTime ω h z ≤ walkCost ω W := by
  calc passageTime ω p h + passageTime ω h z
      ≤ walkCost ω (W.takeUntil h hh) + walkCost ω (W.dropUntil h hh) :=
        add_le_add (passageTime_le_walkCost ω _) (passageTime_le_walkCost ω _)
    _ = walkCost ω W := by rw [← walkCost_append, W.take_spec hh]

/-- A real lower bound for the costs of all walks from `p` to `z` is a lower bound for `T(p, z)`. -/
theorem le_passageTime_of_forall_walk (ω : Config) (p z : ℤ × ℤ) (B : ℝ)
    (hB : ∀ W : grid.Walk p z, B ≤ (walkCost ω W : ℝ)) : B ≤ (passageTime ω p z : ℝ) := by
  have : Nonempty (grid.Walk p z) := grid_connected.preconnected p z
  have h : B.toNNReal ≤ passageTime ω p z :=
    le_ciInf fun W => Real.toNNReal_le_iff_le_coe.2 (hB W)
  exact (Real.le_coe_toNNReal B).trans (by exact_mod_cast h)

end AhlbergHoffman.Ordinary.ExcessOfWalksHittingTailsAux
