/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Dir
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.OrbitAsym
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Transpose

/-!
# The lattice separation premise

`orbitSeparation`: two primal rays escaping from the two ends of a crossed edge and crossing no
edge of the orbit lie in opposite closed semicircles of the velocity direction.  The proof uses
the winding number of the dual line of the orbit, whose far-field values on the two sides of the
velocity differ.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Separation AhlbergHoffman.Planar

theorem grid_adj_iff {x y : Vertex} : grid.Adj x y ↔ squareLattice.Adj x y := by
  rw [squareLattice_eq_fromRel]; rfl

theorem orbitSeparation (L : Config → ℝ) (B : Config → ℝ → Cocycle) : OrbitSeparation L B := by
  intro ξ V hV hV0 gh gl h0h h0l hadjh hadjl hesch hescl hnoh hnol
  have hab : V ξ 0 ≠ 0 ∨ V ξ 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hV0
    ext i; fin_cases i
    · exact hcon.1
    · exact hcon.2
  have hesc : ∀ g : Ray, Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop →
      Tendsto (fun k => nrm (g k)) atTop atTop := fun g hg =>
    tendsto_atTop_mono (fun k => norm_toPlane_le_nrm (g k)) hg
  have hno : ∀ g : Ray, (∀ n, ¬ OrbitCrosses L B ξ (g n, g (n + 1))) →
      ∀ k n, Separation.dualEdge (orbCell ξ) (orbDir ξ) n ≠ (g k, g (k + 1)) ∧
        Separation.dualEdge (orbCell ξ) (orbDir ξ) n ≠ (g (k + 1), g k) :=
    fun g hg k n => not_orbitCrosses_orb (hg k) n
  have h1 : gh 0 = (Separation.dualEdge (orbCell ξ) (orbDir ξ) 0).1 := by
    rw [h0h, dualEdge_orb, orb_zero]; rfl
  have h2 : gl 0 = (Separation.dualEdge (orbCell ξ) (orbDir ξ) 0).2 := by
    rw [h0l, dualEdge_orb, orb_zero]; rfl
  have key := separation_lattice (orbCell_succ ξ) (orb_no_opposite ξ) (asym_orbCell hV) hab
    (fun k => grid_adj_iff.1 (hadjh k)) (fun k => grid_adj_iff.1 (hadjl k)) h1 h2
    (hno gh hnoh) (hno gl hnol) (hesc gh hesch) (hesc gl hescl)
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨dir_subset_upperArc hV0 a, dir_subset_lowerArc hV0 b⟩
  · exact Or.inr ⟨dir_subset_lowerArc hV0 a, dir_subset_upperArc hV0 b⟩

end AhlbergHoffman.A2.PartB.CornerFlux
