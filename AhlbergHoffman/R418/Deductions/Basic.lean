/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays
public import AhlbergHoffman.R418.Sector
public import AhlbergHoffman.R418.Deductions.Geometry
public import AhlbergHoffman.Statements.Main.DifferentiableAtShapeNorm
public import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Interface steps of the deductions

Facts shared by the deductions of the main theorem:

* the smoothness premise is supplied by `R413` through
  `AhlbergHoffman.differentiableAt_shapeNorm` (`Deductions.smooth`);
* the pathwise and convex-geometric facts are in `AhlbergHoffman.R418.Deductions.Geometry`, which this
  module re-exports.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Deductions

variable {P : Measure Config} {μ : PlaneNorm}

/-- **The smoothness premise**, supplied by `R413` through
`differentiableAt_shapeNorm`. -/
theorem smooth [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ) :
    ∀ x ≠ (0 : Plane), DifferentiableAt ℝ μ.1 x :=
  fun x hx => AhlbergHoffman.differentiableAt_shapeNorm P hP μ hμ x hx

end AhlbergHoffman.R418.Deductions
