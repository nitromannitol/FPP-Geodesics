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
public import AhlbergHoffman.A2.Faces.Obligations.Positive.GreenWindingAux

/-!
# The discrete Green identity
Part II, Section 5.3 (prop:positive-area#face-sum: sum the signed transitions around the faces; bonds off the line cancel, line bonds occur once in a consistent orientation).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The discrete Green identity** (Part II, Section 5.3). Let `(W, N)` be a winding pair on the unit
faces and the directed edges of the square lattice, and `ι` an antisymmetric integer function on lattice edges with
finite support. Then twice the sum over the faces `c` of `W c` times the sum of `ι` over the counterclockwise
boundary of `c` is the sum over directed edges of `N e · ι e`. -/
theorem two_mul_finsum_windingFace_boundary (W : ℤ × ℤ → ℤ) (N : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hWN : Planar.IsWindingPair W N) (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (hadj : ∀ x y, ι x y ≠ 0 → Planar.squareLattice.Adj x y)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    2 * ∑ᶠ c : ℤ × ℤ, W c * (((unitFace c).zip ((unitFace c).rotate 1)).map fun q => ι q.1 q.2).sum =
      ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), N p.1 p.2 * ι p.1 p.2 := by
  exact greenWinding_two_mul W N hWN ι hι hadj hfin

end AhlbergHoffman.A2.Faces
