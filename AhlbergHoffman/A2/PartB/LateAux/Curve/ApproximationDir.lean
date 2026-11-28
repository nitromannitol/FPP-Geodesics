/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import Mathlib.Topology.Connected.Basic
public import AhlbergHoffman.A2.PartB.LateAux.DiamondHalfLine
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone
public import AhlbergHoffman.A2.PartA.CommonDirAux
/-!
# Direction of the cell-center half-line approximation

A bounded error from a geometric half-line determines the limiting unit
direction. Apply this to the explicit lattice approximation.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman.Planar

private theorem normalize_pos_smul (w : Plane) {t : ℝ} (ht : 0 < t) :
    ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Uniformly bounded error from nonnegative multiples of a fixed vector
forces convergence of directions for every escaping lattice sequence. -/
theorem tendsto_unitDir_of_halfLine_approximation
    {g : ℕ → ℤ × ℤ} (hesc : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop)
    {w : Plane} {C : ℝ} (hC : 0 ≤ C)
    (hclose : ∀ n, ∃ t : ℝ, 0 ≤ t ∧ ‖toPlane (g n) - t • w‖ ≤ C) :
    Tendsto (fun n => unitDir (g n)) atTop (𝓝 (‖w‖⁻¹ • w)) := by
  have hbound : ∀ᶠ n in atTop,
      dist (unitDir (g n)) (‖w‖⁻¹ • w) ≤ 2 * C * ‖toPlane (g n)‖⁻¹ := by
    filter_upwards [hesc.eventually_gt_atTop (C + 1)] with n hn
    have hnorm : 0 < ‖toPlane (g n)‖ := lt_of_le_of_lt (by linarith only [hC]) hn
    obtain ⟨t, ht, hdist⟩ := hclose n
    have ht' : 0 < t := by
      by_contra ht'
      have he : t = 0 := le_antisymm (le_of_not_gt ht') ht
      rw [he, zero_smul, sub_zero] at hdist
      linarith only [hdist, hn]
    have hh := R418.Trap.norm_unitDir_sub_le (a := t • w) (norm_ne_zero_iff.mp hnorm.ne')
    rw [normalize_pos_smul w ht'] at hh
    have hdist' : ‖t • w - toPlane (g n)‖ ≤ C := by
      rw [norm_sub_rev]
      exact hdist
    rw [dist_comm, dist_eq_norm]
    refine hh.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist' (by norm_num))
      (inv_nonneg.mpr (norm_nonneg _))
  have ht : Tendsto (fun n => 2 * C * ‖toPlane (g n)‖⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using hesc.inv_tendsto_atTop.const_mul (2 * C)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound ht)

end AhlbergHoffman.A2.PartB.Late
