/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSidesAuxGeometry

/-!
# The staircase is a line whose closed sides are its sides

Source: Part I, Section 7 (the staircase is the boundary of its two closed sides; lattice form of "ordered from left to right").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The staircase is a line whose closed sides are its sides** (Part I, Section 7). The staircase of
`q = (a, b)` is a two-sided simple lattice path meeting each column finitely often, any two of its sites adjacent in
the lattice are consecutive on it, its closed upper side is the staircase together with the sites to its left, and its
closed lower side is the staircase together with the sites to its right. -/
theorem stairVertex_isLine_and_sides (a : ℕ+) (b : ℕ) (_hb : b ≤ a) :
    Planar.IsLine Planar.squareLattice (stairVertex a b) ∧ Planar.ColumnFinite (stairVertex a b) ∧
      (∀ m n, Planar.squareLattice.Adj (stairVertex a b m) (stairVertex a b n) → n = m + 1 ∨ m = n + 1) ∧
      stairUpper a b = Set.range (stairVertex a b) ∪ {z | Planar.IsLeftOf (stairVertex a b) z} ∧
      stairLower a b = Set.range (stairVertex a b) ∪ {z | Planar.IsRightOf (stairVertex a b) z} := by
  exact ⟨stairVertex_isLine a b, stairVertex_columnFinite a b,
    fun _ _ h => eq_succ_or_eq_succ_of_adj a b h, stairUpper_eq_range_union a b,
    stairLower_eq_range_union a b⟩

end AhlbergHoffman.Ordinary
