/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.Statements.Plane

/-!
# The lattice symmetries fixing the origin

A2 statement-surface definitions (D2). Source: AH-tex 384 (A2 (i), "all the symmetries of `ℤ²`");
A2-tex 83 (`Rot(x₁, x₂) := (-x₂, x₁)`) and 89 ("reflections and quarter-turn rotations"). See
`docs/A2-SHAPE-SURFACE.md`.

The quarter turn `ρ(x₁, x₂) = (-x₂, x₁)` and the reflection `σ(x₁, x₂) = (x₁, -x₂)` generate the
group of the eight symmetries of `ℤ²` fixing `0` (the dihedral group of order 8); together with the
translations they generate all automorphisms of the grid. A lattice map `g` acts on configurations
by `(g · ω)_e = ω_{g(e)}`, the convention of the shifts `θ_z` (`latticeShift`). `planeRot` and
`planeRefl` are the same maps on the plane `ℝ²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- The quarter-turn rotation `ρ(x₁, x₂) = (-x₂, x₁)` of `ℤ²`, as an automorphism of the grid. -/
def gridRot : grid ≃g grid where
  toFun x := (-x.2, x.1)
  invFun x := (x.2, -x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.mk.injEq,
      ne_eq]
    omega

/-- The reflection `σ(x₁, x₂) = (x₁, -x₂)` of `ℤ²`, as an automorphism of the grid. -/
def gridRefl : grid ≃g grid where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.mk.injEq,
      ne_eq]
    omega

/-- The configuration map induced by the quarter turn: `(ρ · ω)_e = ω_{ρ(e)}`. -/
def rotateConfig (ω : Config) : Config := fun e => ω (gridRot.mapEdgeSet e)

/-- The configuration map induced by the reflection: `(σ · ω)_e = ω_{σ(e)}`. -/
def reflectConfig (ω : Config) : Config := fun e => ω (gridRefl.mapEdgeSet e)

/-- The quarter-turn rotation `(x₁, x₂) ↦ (-x₂, x₁)` of the plane. -/
noncomputable def planeRot (x : Plane) : Plane := !₂[-x 1, x 0]

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)` of the plane. -/
noncomputable def planeRefl (x : Plane) : Plane := !₂[x 0, -x 1]

end AhlbergHoffman.A2
