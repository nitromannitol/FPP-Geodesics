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
public import AhlbergHoffman.A2.Faces.Obligations.Area.ColumnWalkAux

/-!
# The closed column-walk integral vanishes
Part II, Section 5.2 (the closed column walk traverses each edge equally often in both directions).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The closed column-walk integral vanishes** (Part II, Section 5.2). For `|β| ≤ 1` the column
projection of the perimeter of `Q_N` is a closed lattice walk on a line, with unit steps or stays; its integral
`∮ f dg` (with the bond length of the projected steps) is zero. -/
theorem loopIntegral_columnProj_squarePerimeter (ω : Config) (f g : ℤ × ℤ → ℝ) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (hβ : |β| ≤ 1) (N : ℕ) :
    loopIntegral ω f g ((squarePerimeter a N).map (columnProj a β)) = 0 := by
  rw [columnWalk_map_columnProj ha β N]
  exact columnWalk_loopIntegral_smul ω f g _ _ (columnWalk_mult_steps hβ N)

end AhlbergHoffman.A2.Faces
