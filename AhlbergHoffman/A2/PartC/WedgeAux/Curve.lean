/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Planar

/-!
# Closed lattice walks and unit squares in the plane

Helper definitions for the planar argument for geodesic convexity of wedges: the plane curve traced by a closed
walk of `Planar.squareLattice` (the union of its closed embedded unit edges) and the open unit square with a
given lower-left corner (the square indexed by `Planar.winding`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

/-- The plane curve of a closed lattice walk: the union of the closed embedded unit edges of its darts. -/
def walkCurve {u : ℤ × ℤ} (c : squareLattice.Walk u u) : Set Plane :=
  ⋃ d ∈ c.darts, segment ℝ (toPlane d.fst) (toPlane d.snd)

/-- The open unit square with lower-left corner `z`. -/
def openSquare (z : ℤ × ℤ) : Set Plane :=
  {p | (z.1 : ℝ) < p.ofLp 0 ∧ p.ofLp 0 < z.1 + 1 ∧ (z.2 : ℝ) < p.ofLp 1 ∧ p.ofLp 1 < z.2 + 1}

end AhlbergHoffman.A2.PartC
