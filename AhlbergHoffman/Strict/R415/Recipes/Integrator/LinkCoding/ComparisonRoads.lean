/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.LocalRoadRecords
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallLabels

/-! # The actual auxiliary road and the canonical walls in comparison coordinates

The auxiliary road uses an input
rule on I.Ω, four marked periods above the first anchor.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem comparisonFrame_scaled_period (I : Run P p S) (o : Fin 2) :
    comparisonFrame I o ((1/(I.n : ℝ)) • toPlane (I.periods o)) = Pi.single 0 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  rw [periods_toPlane,smul_smul,one_div,inv_mul_cancel₀ hn,one_smul,comparisonFrame_direction]

theorem comparisonFrame_scaled_transverse (I : Run P p S) (o : Fin 2) :
    comparisonFrame I o ((1/(I.n : ℝ)) • toPlane (I.periods (Gauges.transverse o))) = Pi.single 1 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  rw [periods_toPlane,smul_smul,one_div,inv_mul_cancel₀ hn,one_smul,comparisonFrame_transverse]

theorem comparisonFrame_scaled_smul (I : Run P p S) (o : Fin 2) (t : ℝ) (x : Plane) :
    comparisonFrame I o ((1/(I.n : ℝ)) • (t • x)) =
      t • comparisonFrame I o ((1/(I.n : ℝ)) • x) := by
  rw [smul_comm,map_smul]

theorem tracking_components (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (z : ℤ × ℤ) (v : Plane) (axis : Fin 2) (hv : comparisonFrame I o v = Pi.single axis 1)
    (r : ℝ) (hR : ∀ u : ℝ, ‖I.plan.g.frame
      ((1/(I.n : ℝ)) • (walkPoint R u-toPlane z)-R.1.2 u • v)‖ ≤ r) :
    ∀ u : ℝ, ∀ i : Fin 2, |comparisonFrame I o ((1/(I.n : ℝ)) • walkPoint R u) i-
      comparisonFrame I o ((1/(I.n : ℝ)) • toPlane z) i-R.1.2 u*((Pi.single axis (1 : ℝ) : Fin 2 → ℝ) i)| ≤ 2*r := by
  intro u i
  have ht := (norm_comparisonFrame_le I o _).trans
    (mul_le_mul_of_nonneg_left (hR u) (show (0 : ℝ) ≤ 2 by norm_num))
  have hi := (norm_le_pi_norm _ i).trans ht
  simpa only [smul_sub,map_sub,map_smul,hv,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] using hi

theorem twice_tracking_radius_le (I : Run P p S) : 2*((I.plan.g.s : ℝ)/1000) ≤ 1/10 := by
  have hs : (I.plan.g.s : ℝ) < 1 := by exact_mod_cast I.plan.g.s_lt.trans (by norm_num)
  linarith only [hs]

theorem copyDirection_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Recipes.Integrator.copyDirection I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) =
      direction I (Gauges.transverse o) := by
  rw [Recipes.Integrator.copyDirection,copyOrientation_wallCopy,Gauges.orientation_worldKey]
  fin_cases o <;> rfl

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
