/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ComparisonRoads

/-! # Primitive coordinates in translated locality tubes

Edge midpoints cost at most one
scaled frame unit beyond the inspected segment. Private locations translate
by their `location_shift` identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem midpoint_sub_segment_norm_le_one {x y : ℤ × ℤ} (hxy : grid.Adj x y) (θ : unitInterval) :
    ‖(1/2 : ℝ) • (toPlane x+toPlane y)-
      ((1-(θ : ℝ)) • toPlane x+(θ : ℝ) • toPlane y)‖ ≤ 1 := by
  have heq : (1/2 : ℝ) • (toPlane x+toPlane y)-
      ((1-(θ : ℝ)) • toPlane x+(θ : ℝ) • toPlane y) =
      (1/2-(θ : ℝ)) • (toPlane y-toPlane x) := by module
  rw [heq,norm_smul,Real.norm_eq_abs,norm_toPlane_sub_of_adj hxy,mul_one]
  exact abs_le.mpr ⟨by linarith only [θ.2.2],by linarith only [θ.2.1]⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
