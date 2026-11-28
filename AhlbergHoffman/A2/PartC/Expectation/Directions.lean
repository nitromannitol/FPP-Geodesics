/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceLimits

/-! # Displacement limits in the two remaining corner cases

Opposite endpoint directions require no limit for the ratio of their
lengths. Convex combinations of two sequences with the same limit suffice.
The other case uses the vanishing ratio and scales by the longer endpoint.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_tendsto_convex_combination {x y : ℕ → Plane} {w : Plane}
    (hx : Tendsto x atTop (𝓝 w)) (hy : Tendsto y atTop (𝓝 w))
    (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k => (1 - a k) • x k + a k • y k) atTop (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have herr : Tendsto (fun k => ‖x k - w‖ + ‖y k - w‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using (hx.sub_const w).norm.add (hy.sub_const w).norm
  apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) herr
  have h1 : 0 ≤ 1 - a k := sub_nonneg.mpr (ha k).2
  have h2 : 1 - a k ≤ 1 := sub_le_self _ (ha k).1
  have heq : (1 - a k) • x k + a k • y k - w =
      (1 - a k) • (x k - w) + a k • (y k - w) := by module
  rw [heq]
  calc
    _ ≤ ‖(1 - a k) • (x k - w)‖ + ‖a k • (y k - w)‖ := norm_add_le _ _
    _ = (1 - a k) * ‖x k - w‖ + a k * ‖y k - w‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1, abs_of_nonneg (ha k).1]
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (ha k).2 (norm_nonneg _)).trans_eq (one_mul _))

theorem expectation_displacement_limits_of_scaled (u v : ℕ → ℤ × ℤ)
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) {w : Plane} (hw : ‖w‖ = 1)
    (hf : Tendsto (fun k => (s k)⁻¹ • toPlane (v k - u k)) atTop (𝓝 w)) :
    Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 w) ∧
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop := by
  have hw0 : w ≠ 0 := by intro h; simp only [h, norm_zero, zero_ne_one] at hw
  have hpos := hs.eventually (eventually_gt_atTop 0)
  constructor
  · have hn := (hf.norm.inv₀ (norm_ne_zero_iff.mpr hw0)).smul hf
    rw [hw, inv_one, one_smul] at hn
    apply hn.congr'
    filter_upwards [hpos] with k hk
    exact normalize_pos_smul (inv_pos.mpr hk) (toPlane (v k - u k))
  · have hn := hs.atTop_mul_pos (norm_pos_iff.mpr hw0) hf.norm
    apply hn.congr'
    filter_upwards [hpos] with k hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

theorem expectation_displacement_limits_of_opposite (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 (-w)))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 w) ∧
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop := by
  let s : ℕ → ℝ := fun k => ‖toPlane (u k)‖ + ‖toPlane (v k)‖
  let a : ℕ → ℝ := fun k => ‖toPlane (u k)‖ / s k
  have hnorm := tendsto_endpoint_norms u v huv
  have hs : Tendsto s atTop atTop := hnorm.1.atTop_add_atTop hnorm.2
  have hpos := hs.eventually (eventually_gt_atTop 0)
  have ha (k : ℕ) : a k ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · by_cases hz : s k = 0
      · simp only [a, hz, div_zero, zero_le_one]
      · have hp : 0 < s k := lt_of_le_of_ne
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hz)
        apply (div_le_iff₀ hp).mpr
        simpa only [one_mul, s] using le_add_of_nonneg_right (norm_nonneg (toPlane (v k)))
  have hnu : Tendsto (fun k => -unitDir (u k)) atTop (𝓝 w) := by
    simpa only [neg_neg] using hu.neg
  have hcomb := expectation_tendsto_convex_combination hv hnu a ha
  have hf : Tendsto (fun k => (s k)⁻¹ • toPlane (v k - u k)) atTop (𝓝 w) := by
    apply hcomb.congr'
    filter_upwards [hpos] with k hk
    have heq : 1 - a k = ‖toPlane (v k)‖ / s k := by
      dsimp only [a, s] at *
      field_simp [hk.ne']
      ring
    rw [heq, smul_neg, ← sub_eq_add_neg]
    dsimp only [a]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm ‖toPlane (v k)‖,
      mul_comm ‖toPlane (u k)‖, mul_smul, mul_smul, norm_smul_unitDir,
      norm_smul_unitDir, ← smul_sub, R418.toPlane_sub]
  exact expectation_displacement_limits_of_scaled u v s hs hw hf

theorem expectation_displacement_limits_of_ratio_zero (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hratio : Tendsto (fun k => ‖toPlane (u k)‖ / ‖toPlane (v k)‖) atTop (𝓝 0)) :
    Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 vs) ∧
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop := by
  have hcomb : Tendsto (fun k => unitDir (v k) -
      (‖toPlane (u k)‖ / ‖toPlane (v k)‖) • unitDir (u k)) atTop (𝓝 vs) := by
    simpa only [zero_smul, sub_zero] using hv.sub (hratio.smul hu)
  have hf : Tendsto (fun k => ‖toPlane (v k)‖⁻¹ • toPlane (v k - u k)) atTop (𝓝 vs) := by
    apply hcomb.congr
    intro k
    rw [div_eq_mul_inv, mul_comm ‖toPlane (u k)‖, mul_smul, norm_smul_unitDir,
      unitDir, ← smul_sub, R418.toPlane_sub]
  exact expectation_displacement_limits_of_scaled u v (fun k => ‖toPlane (v k)‖)
    (tendsto_endpoint_norms u v huv).2 hvs hf

end AhlbergHoffman.A2.PartC
