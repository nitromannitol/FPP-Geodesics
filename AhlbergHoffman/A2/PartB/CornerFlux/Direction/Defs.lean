/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour
public import AhlbergHoffman.A2.PartB.CornerFlux.Phase
public import AhlbergHoffman.A2.PartB.CornerFlux.Velocity
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Defs
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# Planar vocabulary of the direction reduction

The rotated slope, directions at infinity, proper double rays and the two closed semicircles.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

/-- The flux vector `(-ℓ e₂, ℓ e₁)` of a slope. -/
noncomputable def rotSlope (ℓ : Plane →L[ℝ] ℝ) : Plane :=
  !₂[-ℓ !₂[0, 1], ℓ !₂[1, 0]]

/-- The closed semicircle of unit vectors on the left of `θ`. -/
def upperArc (θ : Plane) : Set Plane :=
  {u | ‖u‖ = 1 ∧ 0 ≤ inner ℝ (planeRot θ) u}

/-- The closed semicircle of unit vectors on the right of `θ`. -/
def lowerArc (θ : Plane) : Set Plane :=
  {u | ‖u‖ = 1 ∧ inner ℝ (planeRot θ) u ≤ 0}

end AhlbergHoffman.A2.PartB.CornerFlux
