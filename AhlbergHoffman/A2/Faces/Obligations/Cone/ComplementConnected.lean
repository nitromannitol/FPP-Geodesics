/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Faces.Obligations.Cone.ComplementConnectedAuxCone

/-!
# The complement of a translated pointed cone is connected in the lattice
Part IV, Section 4 (the open complement of this translated cone is connected and contains arbitrarily late vertices of E); Part II, Section 5.3.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The complement of a translated pointed cone is connected in the lattice** (Part IV, Section 4).
Let `C` be a closed convex cone on which some linear form is positive away from `0`. Any two sites outside `p + C` are joined
by a nearest-neighbour walk none of whose vertices lies in `p + C`. -/
theorem exists_walk_avoiding_cone (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (ρ₀ : Plane →L[ℝ] ℝ) (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x)
    (p : Plane) (z z' : ℤ × ℤ) (hz : toPlane z - p ∉ C) (hz' : toPlane z' - p ∉ C) :
    ∃ w : Planar.squareLattice.Walk z z', ∀ v ∈ w.support, toPlane v - p ∉ C := by
  obtain ⟨w, hw⟩ := coneComplConn_main C hCc hCv hCk ρ₀ hρ₀ p z z' hz hz'
  exact ⟨w, hw⟩

end AhlbergHoffman.A2.Faces
