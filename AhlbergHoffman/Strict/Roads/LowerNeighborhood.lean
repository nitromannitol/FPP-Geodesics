/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.UniformRegion

/-! # A face-uniform neighborhood for the central crossing length

Only the supporting form, the two
prescribed face endpoints and the inverse-frame column bound are used.
No differentiability or strict convexity of the shape is assumed.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

theorem exists_lower_neighborhood {μ : PlaneNorm} (f : FlatFace μ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η → (g.s : ℝ) < η →
        1/2 ≤ f.h (directionA g) ∧
          ‖f.h‖ * ‖g.frame.symm.toContinuousLinearMap‖ * ((g.s : ℝ)/1000) ≤ 1/4 := by
  let H := ‖f.h‖
  let M := ‖f.a‖ + ‖f.b‖ + 2
  have hH : 0 ≤ H := norm_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let η := min 1 (min (1/(2*(H+1))) (1/(H*M+1)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηH : η ≤ 1/(2*(H+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hηM : η ≤ 1/(H*M+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hHH : H*η ≤ 1/2 := by
    calc _ ≤ H*(1/(2*(H+1))) := mul_le_mul_of_nonneg_left hηH hH
         _ ≤ 1/2 := by
           rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2*(H+1))]
           linarith only [hH]
  have hHM : H*M*η ≤ 1 := by
    calc _ ≤ (H*M)*(1/(H*M+1)) := mul_le_mul_of_nonneg_left hηM (mul_nonneg hH hM)
         _ ≤ 1 := by
           rw [mul_one_div, div_le_iff₀ (by positivity : 0 < H*M+1)]
           linarith only [mul_nonneg hH hM]
  refine ⟨η, hη, hη1, ?_⟩
  intro g ha hb hs
  have hcols : ‖g.frame.symm.toContinuousLinearMap‖ ≤ M :=
    norm_frameInverse_le_of_near f g (ha.trans_le hη1) (hb.trans_le hη1)
  have hend := face_form_endpoints f
  have hv : 1/2 ≤ f.h (g.frame.symm (Pi.single 0 1)) := by
    have hh := (f.h.le_opNorm (g.frame.symm (Pi.single 0 1)-f.a)).trans
      (mul_le_mul_of_nonneg_left ha.le hH)
    rw [map_sub, hend.1, Real.norm_eq_abs] at hh
    linarith only [abs_le.mp hh, hHH]
  have hw : 0 ≤ f.h (g.frame.symm (Pi.single 1 1)) := by
    have hh := (f.h.le_opNorm (g.frame.symm (Pi.single 1 1)-f.b)).trans
      (mul_le_mul_of_nonneg_left hb.le hH)
    rw [map_sub, hend.2, Real.norm_eq_abs] at hh
    linarith only [abs_le.mp hh, hHH]
  constructor
  · rw [directionA, map_add, map_smul, smul_eq_mul]
    exact hv.trans (le_add_of_nonneg_right (mul_nonneg (road_s_bounds g).1.le hw))
  · have hsr : 0 ≤ (g.s : ℝ)/1000 := (div_pos (road_s_bounds g).1 (by norm_num)).le
    have hsmall : H*M*((g.s : ℝ)/1000) ≤ 1/1000 := by
      have hh := (mul_le_mul_of_nonneg_left hs.le (mul_nonneg hH hM)).trans hHM
      linarith only [hh]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcols hH) hsr).trans
      (hsmall.trans (by norm_num))

end AhlbergHoffman.Strict.Roads
