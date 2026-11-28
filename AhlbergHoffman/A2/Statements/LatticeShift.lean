/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import AhlbergHoffman.Statements.Config

/-!
# The lattice shifts `θ_z`

A2 statement-surface definition (D1). Source: A2-tex 75–83, equation (2.1)
`(θ_z ω)_e := ω_{e+z}`; AH-tex 375 ("shift invariant"). See `docs/A2-SHAPE-SURFACE.md`.

`gridTranslate z` is the translation `x ↦ x + z` of `ℤ²` as an automorphism of the grid,
`edgeTranslate z e` is the translated edge `e + z = {x + z, y + z}`, and `latticeShift z` is the
configuration map `θ_z`. With this convention `T_{θ_z ω}(x, y) = T_ω(x + z, y + z)`, and
`latticeShift z` is the underlying function of the shift `Shape.shift z` of the A1 development
(`A2/Shape/Basic.lean`, `latticeShift_eq_shift`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- The translation `x ↦ x + z` of `ℤ²`, as an automorphism of the grid. -/
def gridTranslate (z : ℤ × ℤ) : grid ≃g grid where
  toEquiv := Equiv.addRight z
  map_rel_iff' := by
    intro a b
    obtain ⟨z1, z2⟩ := z
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_addRight]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Prod.mk_add_mk, Prod.mk.injEq, ne_eq]
    omega

/-- The translate `e + z` of an edge `e = {x, y}`: the edge `{x + z, y + z}`. -/
def edgeTranslate (z : ℤ × ℤ) (e : Edge) : Edge := (gridTranslate z).mapEdgeSet e

/-- **The lattice shift** `θ_z` (A2-tex (2.1)): `(θ_z ω)_e = ω_{e+z}`. -/
def latticeShift (z : ℤ × ℤ) (ω : Config) : Config := fun e => ω (edgeTranslate z e)

end AhlbergHoffman.A2
