/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.TubeCoordinates

/-! # Actual edge and private primitive locations in locality tubes

These inclusions refer to the
original primitive product, including its translated private indices.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem primitiveLocation_environment_edge (I : Run P p S) (T : Set Edge) (w : WorldKey)
    (z : ℤ × ℤ) (e : Edge) (x y : ℤ × ℤ) (he : e.1 = s(x,y)) :
    Gauges.primitiveLocation I (World.environmentCoordinate T w (Bridge.edgeShift z e)) =
      (1/2 : ℝ) • (toPlane x+toPlane y)+toPlane z := by
  change Sym2.lift _ (Bridge.edgeShift z e).1 = _
  rw [Bridge.coe_edgeShift,he]
  change (1/2 : ℝ) • (toPlane (x+z)+toPlane (y+z)) = _
  simp only [R418.toPlane_add]
  module

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
