/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwInsertAux

/-!
# Inserting an end into a counterclockwise list
Part III, Section 3; Part II, Section 5.1 (lem:variation: the cyclic order of finitely many distinct ends; insertion of an end into a counterclockwise list).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Inserting an end into a counterclockwise list** (Part III, Section 3; Part II, Section 5.1). Let `L`
be a counterclockwise list of lattice rays with pairwise finite intersections, and `g` a lattice ray with finite
intersection with each member that does not coalesce with any of them. Then `g` can be inserted at some position (after the first member, if the list is nonempty)
so that the list is again counterclockwise. -/
theorem exists_insertIdx_isCCWEndList (L : List (ℕ → ℤ × ℤ)) (g : ℕ → ℤ × ℤ)
    (hL : ∀ h ∈ L, Planar.IsRay Planar.squareLattice h) (hg : Planar.IsRay Planar.squareLattice g)
    (hLfin : L.Pairwise fun h h' => (range h ∩ range h').Finite)
    (hgfin : ∀ h ∈ L, (range g ∩ range h).Finite) (hccw : IsCCWEndList L)
    (hne : ∀ h ∈ L, ¬ Coalesce g h) :
    ∃ j : ℕ, j ≤ L.length ∧ (L = [] ∨ 1 ≤ j) ∧ IsCCWEndList (L.insertIdx j g) := by
  exact ccwInsert_exists L g hL hg hLfin hgfin hccw hne

end AhlbergHoffman.A2.Faces
