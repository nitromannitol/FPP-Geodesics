/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.Geometry
public import AhlbergHoffman.Strict.R415.P1.Geometry.AnchorSelection
public import AhlbergHoffman.Strict.R415.P1.Geometry.FrameTracking
public import AhlbergHoffman.Strict.R415.P1.Geometry.Determinant

/-! # Coordinates and crossing windows for the positive road bound

The coordinate functionals are
exactly the inverse of the two columns A and B. Their error bound is uniform
for every fixed `s < 1/4`.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

variable {μ : PlaneNorm} {f : FlatFace μ}

def roadCoordA (g : RoadGeometry f) : Plane →L[ℝ] ℝ :=
  (1 - (g.s : ℝ) ^ 2)⁻¹ •
    ((ContinuousLinearMap.proj 0).comp g.frame.toContinuousLinearMap -
      (g.s : ℝ) • (ContinuousLinearMap.proj 1).comp g.frame.toContinuousLinearMap)

def roadCoordB (g : RoadGeometry f) : Plane →L[ℝ] ℝ :=
  (1 - (g.s : ℝ) ^ 2)⁻¹ •
    ((ContinuousLinearMap.proj 1).comp g.frame.toContinuousLinearMap -
      (g.s : ℝ) • (ContinuousLinearMap.proj 0).comp g.frame.toContinuousLinearMap)

theorem road_s_bounds (g : RoadGeometry f) : 0 < (g.s : ℝ) ∧ (g.s : ℝ) < 1 / 4 := by
  constructor
  · exact_mod_cast g.s_pos
  · have hh : (g.s : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast g.s_lt
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hh
    exact hh

theorem road_s_den_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  obtain ⟨h0, h1⟩ := road_s_bounds g
  nlinarith only [h0, h1]

theorem roadCoordA_apply (g : RoadGeometry f) (x : Plane) :
    roadCoordA g x = (g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ) ^ 2) := by
  change (1 - (g.s : ℝ) ^ 2)⁻¹ * (g.frame x 0 - (g.s : ℝ) * g.frame x 1) = _
  rw [div_eq_mul_inv]
  ring

theorem roadCoordB_apply (g : RoadGeometry f) (x : Plane) :
    roadCoordB g x = (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ) ^ 2) := by
  change (1 - (g.s : ℝ) ^ 2)⁻¹ * (g.frame x 1 - (g.s : ℝ) * g.frame x 0) = _
  rw [div_eq_mul_inv]
  ring

@[simp] theorem roadCoordA_directionA (g : RoadGeometry f) : roadCoordA g (directionA g) = 1 := by
  rw [roadCoordA_apply, frame_directionA]
  norm_num
  simpa only [pow_two] using div_self (road_s_den_pos g).ne'

@[simp] theorem roadCoordA_directionB (g : RoadGeometry f) : roadCoordA g (directionB g) = 0 := by
  rw [roadCoordA_apply, frame_directionB]
  norm_num

@[simp] theorem roadCoordB_directionA (g : RoadGeometry f) : roadCoordB g (directionA g) = 0 := by
  rw [roadCoordB_apply, frame_directionA]
  norm_num

@[simp] theorem roadCoordB_directionB (g : RoadGeometry f) : roadCoordB g (directionB g) = 1 := by
  rw [roadCoordB_apply, frame_directionB]
  norm_num
  simpa only [pow_two] using div_self (road_s_den_pos g).ne'

private theorem inverse_shear_bound {s x y N : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4)
    (hN : 0 ≤ N) (hx : |x| ≤ N) (hy : |y| ≤ N) :
    |(x - s * y) / (1 - s ^ 2)| ≤ (4 / 3) * N := by
  have hden : 0 < 1 - s ^ 2 := by nlinarith only [hs0, hs1]
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  have hnum : |x - s * y| ≤ (1 + s) * N := by
    calc
      _ ≤ |x| + |s * y| := abs_sub _ _
      _ = |x| + s * |y| := by rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ N + s * N := add_le_add hx (mul_le_mul_of_nonneg_left hy hs0)
      _ = _ := by ring
  have hprod : 0 ≤ (1 + s) * (1 - 4 * s) * N :=
    mul_nonneg (mul_nonneg (by linarith only [hs0]) (by linarith only [hs1])) hN
  nlinarith only [hnum, hprod]

theorem abs_roadCoordA_le (g : RoadGeometry f) (x : Plane) :
    |roadCoordA g x| ≤ (4 / 3) * ‖g.frame x‖ := by
  rw [roadCoordA_apply]
  exact inverse_shear_bound (road_s_bounds g).1.le (road_s_bounds g).2.le (norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 0)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 1)

theorem abs_roadCoordB_le (g : RoadGeometry f) (x : Plane) :
    |roadCoordB g x| ≤ (4 / 3) * ‖g.frame x‖ := by
  rw [roadCoordB_apply]
  exact inverse_shear_bound (road_s_bounds g).1.le (road_s_bounds g).2.le (norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 1)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 0)

theorem determinant_directions_ne_zero (g : RoadGeometry f) :
    directionA g 0 * directionB g 1 - directionA g 1 * directionB g 0 ≠ 0 := by
  have hvw := R415.P1.frame_axes_determinant_ne_zero g.frame
  have he : directionA g 0 * directionB g 1 - directionA g 1 * directionB g 0 =
      (1 - (g.s : ℝ) ^ 2) *
        (g.frame.symm (Pi.single 0 1) 0 * g.frame.symm (Pi.single 1 1) 1 -
          g.frame.symm (Pi.single 0 1) 1 * g.frame.symm (Pi.single 1 1) 0) := by
    simp only [directionA, directionB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact mul_ne_zero (road_s_den_pos g).ne' hvw

end AhlbergHoffman.Strict.Roads
