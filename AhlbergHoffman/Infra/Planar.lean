/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.Planar.Strip
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.LineFar
public import AhlbergHoffman.Infra.Planar.LineOrient
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.TreeSides
public import AhlbergHoffman.Infra.Planar.Square
public import AhlbergHoffman.Infra.Planar.TreeAngle

/-!
# Planar separation for lattice paths in `ℤ²`

The discrete Jordan-type facts used in the proof of the Ahlberg–Hoffman theorems under A1.

* `Planar/Lattice`: the square lattice, rays and lines, walks along sequences and straight
  segments, directions and their counterclockwise order, quarter turns and reflections.
* `Planar/Cocycle`: crossing counts and the two jump relations of a winding number, with their
  local consequences at a vertex.
* `Planar/Winding`: winding numbers of closed walks and the Jordan theorem for simple lattice
  polygons, with orientation (`exists_winding_of_isCycle`).
* `Planar/Strip`: walks crossing a strip or a half-plane between alternating boundary points
  meet; first hits, last visits and the end order of walks going to `s = +∞`.
* `Planar/Line`: the two sides of a two-sided infinite path, and their invariance under walks,
  reversal, translation, quarter turns and reflection.
* `Planar/LineWinding`: winding numbers of lines meeting each column finitely often and the
  Jordan theorem for such lines (`not_isLeftOf_and_isRightOf`, `isLeftOf_iff`).
* `Planar/LineFar`: far-field sides between two cones (`exists_isRightOf_of_slopeCone`) and lines
  with common tails (`finite_setOf_isRightOf_ne`).
* `Planar/LineOrient`: orientation of lines going right at both ends, remote points outside a
  cone (`exists_isLeftOf_of_slopeCone`) and the end order (`eventually_isRightOf_iff`).
* `Planar/TreeOrder`: tree-like rays, the line formed by two rays, and the circular order of rays
  from a common root by lexicographic codes (cylinders are intervals; translations, quarter turns,
  reflection).
* `Planar/TreeSides`: the circular order and the sides of lines (`treeSBtw_iff_isRightOf`), and
  the circular order and the end order (`treeSBtw_iff_eventuallyBelow`).
* `Planar/Square`: the clockwise boundary of a square, the angles of lattice points
  (`latticeAngle`) and their turning along the boundary.
* `Planar/TreeAngle`: the circular order and the eventual angles of rays
  (`treeSBtw_of_eventually_mem`), by the box argument.
-/
