/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.Records
public import AhlbergHoffman.Strict.Roads.IntervalDefect

/-! # Actual signed road costs and their calibrated errors

The cost is the
signed difference of the physical occurrence-cost primitive, with the
linear supporting form subtracted. Reverse bookkeeping negates it.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P1

def vertexSignedCost (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk) (a b : ℤ) : ℝ :=
  Roads.costPrimitive ω R b-Roads.costPrimitive ω R a-
    h (toPlane (R.1.1 b)-toPlane (R.1.1 a))

end AhlbergHoffman.Strict.R415.P1
