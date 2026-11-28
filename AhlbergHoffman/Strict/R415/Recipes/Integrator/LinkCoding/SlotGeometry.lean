/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RegisteredInterpolation

/-! # Fixed marked-period blocks around both walls of slot zero

The exact phase displacement, rather than a random maximum, bounds the clocks.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem coordinates_wall_displacement (I : Run P p S) (H : ℕ) (h : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    (Links.coordinates I (Gauges.worldKey kind o 0)
      (toPlane (Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω))).2 =
      (j : ℝ)*(I.plan.g.s : ℝ) + Gauges.phaseFraction I
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω) := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  simp only [Gauges.displacement,nominalOrigin_wallCopy,copyOrientation_wallCopy,
    Gauges.orientation_worldKey,R418.toPlane_add,R418.toPlane_zsmul,
    offsetVector_toPlane I H h,periods_toPlane]
  simp only [Links.coordinates,Gauges.origin_worldKey,Gauges.orientation_worldKey]
  have h0 : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  simp only [h0,sub_zero,smul_add,smul_smul,one_div]
  fin_cases o
  · change I.plan.g.frame (((I.n : ℝ)⁻¹ * ((j : ℝ) * (I.n : ℝ))) • directionA I.plan.g +
      ((I.n : ℝ)⁻¹ * (Gauges.phaseFraction I _ * (I.n : ℝ))) • directionB I.plan.g) 1 = _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      frame_directionA,frame_directionB]
    field_simp
    norm_num [Pi.single_apply]
  · change I.plan.g.frame (((I.n : ℝ)⁻¹ * ((j : ℝ) * (I.n : ℝ))) • directionB I.plan.g +
      ((I.n : ℝ)⁻¹ * (Gauges.phaseFraction I _ * (I.n : ℝ))) • directionA I.plan.g) 0 = _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      frame_directionA,frame_directionB]
    field_simp
    norm_num [Pi.single_apply]

theorem slot_center_clock_bounds (I : Run P p S) (H : ℕ) (h : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (hj : j ∈ Icc 0 1) (ω : I.Ω) :
    -3/2 < (Links.wall I (Gauges.worldKey kind o 0) j ω).1.2
      (Links.center I (Gauges.worldKey kind o 0) j ((I.plan.g.s : ℝ)/2) ω) ∧
    (Links.wall I (Gauges.worldKey kind o 0) j ω).1.2
      (Links.center I (Gauges.worldKey kind o 0) j ((I.plan.g.s : ℝ)/2) ω) < 1/2 := by
  rw [Links.center,P1.clock_cutParameter,coordinates_wall_displacement I H h]
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hs1 : (I.plan.g.s : ℝ) < 1 := by
    exact_mod_cast I.plan.g.s_lt.trans (by norm_num : (1/4 : ℚ) < 1)
  have hφ := phaseFraction_bounds I
    (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) ω)
  obtain ⟨hlo,hhi⟩ := hj
  interval_cases j <;> norm_num <;> constructor <;> linarith only [hs0,hs1,hφ.1,hφ.2]

theorem slot_window_clock_bounds (I : Run P p S) (H : ℕ) (h : MeanSide I H)
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (hj : j ∈ Icc 0 1) (ω : I.Ω) (u : ℝ)
    (hu : |(Links.wall I (Gauges.worldKey kind o 0) j ω).1.2 u -
      (Links.wall I (Gauges.worldKey kind o 0) j ω).1.2
        (Links.center I (Gauges.worldKey kind o 0) j ((I.plan.g.s : ℝ)/2) ω)| ≤
          (I.plan.g.s : ℝ)/25) :
    cutParameter (Links.wall I (Gauges.worldKey kind o 0) j ω) (-2) ≤ u ∧
      u ≤ cutParameter (Links.wall I (Gauges.worldKey kind o 0) j ω) 2 := by
  have hb := slot_center_clock_bounds I H h kind o j hj ω
  have hs1 : (I.plan.g.s : ℝ) < 1 := by
    exact_mod_cast I.plan.g.s_lt.trans (by norm_num : (1/4 : ℚ) < 1)
  have hw := abs_le.mp hu
  constructor
  · apply (cutParameter_le_iff _ _ _).mpr
    linarith only [hb.1,hw.1,hs1]
  · exact ((P1.lt_cutParameter_iff _ _ _).mpr (by linarith only [hb.2,hw.2,hs1])).le

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
