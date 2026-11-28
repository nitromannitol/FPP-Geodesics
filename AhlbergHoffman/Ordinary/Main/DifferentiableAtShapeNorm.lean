/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Main.Differentiability

/-!
# Provider of the differentiability theorem under A1

Assumption A1 is the atomless case of the broader law (Part I, Section 1).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.differentiableAt_shapeNorm` (Part I, Section 6). -/
theorem differentiableAt_shapeNorm (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x :=
  differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ x hx

end AhlbergHoffman.Ordinary.Main
