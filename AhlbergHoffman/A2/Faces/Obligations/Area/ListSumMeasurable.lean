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
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurableAux

/-!
# List sums are measurable in the environment
Part II, Section 5.2 (H_F is measurable by countable finite lists, the order test and the integral of piecewise linear functions).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **List sums are measurable in the environment** (Part II, Section 5.2). If the potentials
`f_i(ω, x)` are measurable in `ω` for every site `x`, then for every finite list of indices and every closed vertex list
the list sum `Σ_i ∮ f_i df_{i+1}` is a measurable function of `ω`. -/
theorem measurable_listSum {ι : Type*} (fs : ι → Config → ℤ × ℤ → ℝ)
    (hfs : ∀ i x, Measurable fun ω => fs i ω x) (l : List ι) (W : List (ℤ × ℤ)) :
    Measurable fun ω => listSum ω (l.map fun i => fs i ω) W := by
  exact faceSupMeas_measurable_listSum fs hfs l W

end AhlbergHoffman.A2.Faces
