/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Network_CalibratedCost
import AhlbergHoffman.Strict.Roads.Measurable
import AhlbergHoffman.Strict.Roads.Positions
import Mathlib.MeasureTheory.Function.Floor

/-! # Signed cost and calibrated error at real occurrence parameters

Additional marked
anchors need not be lattice vertices. The interpolation retains their
fractional edge costs and gives the same complete-period error bound.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P1

def roadSignedCost (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk) (u v : ℝ) : ℝ :=
  Roads.interpolateSequence (Roads.costPrimitive ω R) v-
    Roads.interpolateSequence (Roads.costPrimitive ω R) u-h (walkPoint R v-walkPoint R u)

theorem roadSignedCost_int (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk) (i j : ℤ) :
    roadSignedCost h ω R i j = vertexSignedCost h ω R i j := by
  simp only [roadSignedCost,Roads.interpolateSequence_int,Roads.walkPoint_int,vertexSignedCost]

end AhlbergHoffman.Strict.R415.P1
