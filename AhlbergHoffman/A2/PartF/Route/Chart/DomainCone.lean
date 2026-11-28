/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The angular estimate for the quarter turn

An arc of radius less than ten degrees centred in the upper diagonal
sector lies in the cone of (C1).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartF.ChartAux

theorem cone_of_large_inner {x y a b : ℝ}
    (hc : x ^ 2 + y ^ 2 = 1) (hd : a ^ 2 + b ^ 2 = 1)
    (hxy : |x| ≤ y) (hip : 123 / 125 < a * x + b * y) :
    2 / 3 * |a| < b := by
  let p := a * x + b * y
  let t := x * b - y * a
  have hp : 123 / 125 < p := hip
  have hpt : p ^ 2 + t ^ 2 = 1 := by
    dsimp [p, t]
    nlinarith only [congrArg (fun z : ℝ => z * (a ^ 2 + b ^ 2)) hc, hd]
  have hp0 : 0 < p := by linarith only [hp]
  have hpa : 5 * |t| < p := by
    have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have hp2 : (123 / 125 : ℝ) ^ 2 < p ^ 2 := by nlinarith only [hp, hp0]
    by_contra hn
    have hs := mul_self_le_mul_self hp0.le (le_of_not_gt hn)
    nlinarith only [hpt, ht2, hp2, hs]
  have hy0 : 0 < y := by
    have hx0 := abs_nonneg x
    have hx2 := sq_abs x
    nlinarith only [hc, hxy, hx0, hx2]
  have ha : a = p * x - t * y := by
    dsimp [p, t]
    linear_combination -a * hc
  have hb : b = p * y + t * x := by
    dsimp [p, t]
    linear_combination -b * hc
  have habs : |a| ≤ p * |x| + |t| * y := by
    rw [ha]
    calc
      |p * x - t * y| ≤ |p * x| + |t * y| := abs_sub _ _
      _ = p * |x| + |t| * y := by rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hy0]
  have htx : -(|t| * |x|) ≤ t * x := by
    simpa only [abs_mul] using neg_abs_le (t * x)
  have hprod' : 0 ≤ (2 * p + 3 * |t|) * (y - |x|) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
  have hstrict : 0 < (p - 5 * |t|) * y := mul_pos (sub_pos.mpr hpa) hy0
  nlinarith only [habs, htx, hb, hprod', hstrict]

theorem angle_mem_upper_cone {c d : Plane} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hsector : |c 0| ≤ c 1)
    (ha : InnerProductGeometry.angle d c < Real.pi / 18) :
    2 * sJ * |d 0| < d 1 := by
  have hc2 : c 0 ^ 2 + c 1 ^ 2 = 1 := by
    rw [← Convex.norm_sq_eq, hc]
    norm_num
  have hd2 : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    rw [← Convex.norm_sq_eq, hd]
    norm_num
  have hapos := InnerProductGeometry.angle_nonneg d c
  have hb := Real.one_sub_sq_div_two_le_cos (x := InnerProductGeometry.angle d c)
  have hpi := Real.pi_lt_d2
  have hcangle := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hd hc
  rw [Convex.inner_eq] at hcangle
  have hinner : 123 / 125 < d 0 * c 0 + d 1 * c 1 := by
    rw [hcangle]
    nlinarith only [hb, ha, hapos, hpi, Real.pi_pos]
  have hcone := cone_of_large_inner hc2 hd2 hsector hinner
  norm_num only [sJ, mul_one_div] at *
  exact hcone

end AhlbergHoffman.A2.PartF.ChartAux
