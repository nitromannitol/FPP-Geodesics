/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# The norm difference along a long segment: convexity and gradient continuity

Source: Part I, Section 7 and (7.6) ("the gradient along the segment from z - b to z
converges uniformly to F_u ... integration gives the first-order term").

For a norm `μ` that is differentiable away from `0`:

* `fderiv_smul_eq`: the derivative is homogeneous of degree `0`;
* `fderiv_apply_sub_le`, `sub_le_fderiv_apply_sub`: the convexity bounds
  `Dμ(z - b) b ≤ μ z - μ (z - b) ≤ Dμ(z) b`;
* `norm_unitDir_sub_le`: translating a far point by `b` moves its direction by at most `2 ‖b‖ / ‖z‖`;
* `exists_delta_M`: the conclusion of `abs_norm_sub_norm_sub_fderiv_le`, obtained from the two convexity bounds and the continuity of
  `Dμ` at `u`.
-/

public section

open Filter Set Topology Metric

namespace AhlbergHoffman.Ordinary.NormIncrementAux

/-- Translating a nonzero point `z` by `-b` moves its direction by at most `2 ‖b‖ / ‖z‖`. -/
theorem norm_unitDir_sub_le {a z : Plane} (hz : z ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖z‖⁻¹ • z‖ ≤ 2 * ‖a - z‖ / ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hz'.ne', le_div_iff₀ hz']
    linarith
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : ‖a‖⁻¹ • a - ‖z‖⁻¹ • z = ‖z‖⁻¹ • (a - z) + (‖a‖⁻¹ - ‖z‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖a‖⁻¹ - ‖z‖⁻¹| * ‖a‖ = |‖z‖ - ‖a‖| / ‖z‖ := by
    rw [inv_sub_inv ha'.ne' hz'.ne', abs_div, abs_of_pos (mul_pos ha' hz')]
    field_simp
  rw [h1]
  have h2 : |‖z‖ - ‖a‖| ≤ ‖a - z‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a z
  rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hz']
  linarith

/-- The derivative of a norm is homogeneous of degree `0`: it is invariant under positive scaling. -/
theorem fderiv_smul_eq (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {x : Plane} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (⇑μ.1) (c • x) = fderiv ℝ (⇑μ.1) x := by
  have hs := (Convex.isSupportAt_iff (μ := μ.1) μ.2).1 (Convex.isSupportAt_fderiv (μ := μ.1) μ.2 hx (hd x hx))
  have hs' : Convex.IsSupportAt μ.1 (fderiv ℝ (⇑μ.1) x) (c • x) := by
    rw [Convex.isSupportAt_iff (μ := μ.1) μ.2]
    refine ⟨hs.1, ?_⟩
    rw [map_smul, smul_eq_mul, hs.2, map_smul_eq_mul, Real.norm_of_nonneg hc.le]
  exact (hs'.eq_fderiv μ.2 (hd _ (smul_ne_zero hc.ne' hx))).symm

/-- Convexity, lower bound: `Dμ(v)(w - v) ≤ μ(w) - μ(v)` for `v ≠ 0`. -/
theorem fderiv_apply_sub_le (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {w v : Plane} (hv : v ≠ 0) : fderiv ℝ (⇑μ.1) v (w - v) ≤ μ.1 w - μ.1 v := by
  have hs := (Convex.isSupportAt_iff (μ := μ.1) μ.2).1 (Convex.isSupportAt_fderiv (μ := μ.1) μ.2 hv (hd v hv))
  have h1 := hs.1 w
  rw [map_sub]
  linarith [hs.2]

/-- Convexity, upper bound: `μ(w) - μ(v) ≤ Dμ(w)(w - v)` for `w ≠ 0`. -/
theorem sub_le_fderiv_apply_sub (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {w v : Plane} (hw : w ≠ 0) : μ.1 w - μ.1 v ≤ fderiv ℝ (⇑μ.1) w (w - v) := by
  have hs := (Convex.isSupportAt_iff (μ := μ.1) μ.2).1 (Convex.isSupportAt_fderiv (μ := μ.1) μ.2 hw (hd w hw))
  have h1 := hs.1 v
  rw [map_sub]
  linarith [hs.2]

/-- Near the unit vector `u`, in direction, the derivative of `μ` is uniformly close to `Dμ(u)`: if the normalized
point `‖v‖⁻¹ v` is within `η` of `u` then `‖Dμ(v) - Dμ(u)‖ < ε`. -/
theorem exists_dist_fderiv_lt (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {u : Plane} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : Plane, v ≠ 0 → dist (‖v‖⁻¹ • v) u < η →
      ‖fderiv ℝ (⇑μ.1) v - fderiv ℝ (⇑μ.1) u‖ < ε := by
  have hcont := Convex.continuousOn_fderiv (μ := μ.1) μ.2 hd
  have hat : ContinuousAt (fderiv ℝ (⇑μ.1)) u := hcont.continuousAt (isOpen_ne.mem_nhds hu)
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hat ε hε
  refine ⟨η, hη, fun v hv hvη => ?_⟩
  have := h hvη
  rwa [fderiv_smul_eq μ hd hv (inv_pos.2 (norm_pos_iff.2 hv)), dist_eq_norm] at this

/-- **The norm difference along a long segment** (Part I, Section 7 and (7.6)). The first-order estimate
`|μ z - μ (z - b) - Dμ(u) b| ≤ ε ‖b‖` holds whenever `M ‖b‖ ≤ ‖z‖` and the direction of `z` is within `δ` of `u`. -/
theorem exists_delta_M (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    (u : Plane) (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℝ, 2 ≤ M ∧ ∀ z b : Plane, M * ‖b‖ ≤ ‖z‖ → ‖‖z‖⁻¹ • z - u‖ ≤ δ →
      |μ.1 z - μ.1 (z - b) - fderiv ℝ (⇑μ.1) u b| ≤ ε * ‖b‖ := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨η, hη, hcl⟩ := exists_dist_fderiv_lt μ hd hu0 hε
  refine ⟨min (η / 4) (1 / 2), lt_min (by positivity) (by norm_num), max 2 (8 / η), le_max_left _ _, ?_⟩
  intro z b hMb hz
  have hδ1 : min (η / 4) (1 / 2) ≤ η / 4 := min_le_left _ _
  have hδ2 : min (η / 4) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, hu] at hz
    linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hM2 : 2 * ‖b‖ ≤ ‖z‖ := (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg b)).trans hMb
  have hzb0 : z - b ≠ 0 := by
    intro h
    have : z = b := sub_eq_zero.1 h
    rw [this] at hM2 hzpos
    linarith
  have hMpos : 0 < max 2 (8 / η) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- the direction of `z - b` is within `η / 4` of that of `z`
  have hdir : ‖‖z - b‖⁻¹ • (z - b) - ‖z‖⁻¹ • z‖ ≤ η / 4 := by
    refine (norm_unitDir_sub_le hz0).trans ?_
    have e : z - b - z = -b := by abel
    rw [e, norm_neg, div_le_iff₀ hzpos]
    have h8 : 8 / η ≤ max 2 (8 / η) := le_max_right _ _
    have h8' : 8 ≤ max 2 (8 / η) * η := by
      have := mul_le_mul_of_nonneg_right h8 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    nlinarith [norm_nonneg b, mul_le_mul_of_nonneg_left hMb hη.le]
  have hzu : dist (‖z‖⁻¹ • z) u < η := by
    rw [dist_eq_norm]; linarith
  have hzbu : dist (‖z - b‖⁻¹ • (z - b)) u < η := by
    rw [dist_eq_norm]
    have := norm_add_le (‖z - b‖⁻¹ • (z - b) - ‖z‖⁻¹ • z) (‖z‖⁻¹ • z - u)
    rw [sub_add_sub_cancel] at this
    linarith
  have h1 := hcl z hz0 hzu
  have h2 := hcl (z - b) hzb0 hzbu
  have hlo := fderiv_apply_sub_le μ hd (w := z) hzb0
  have hhi := sub_le_fderiv_apply_sub μ hd (w := z) (v := z - b) hz0
  have e : z - (z - b) = b := by abel
  rw [e] at hlo hhi
  have hb1 : |fderiv ℝ (⇑μ.1) z b - fderiv ℝ (⇑μ.1) u b| ≤ ε * ‖b‖ := by
    rw [← sub_apply]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h1.le (norm_nonneg b))).trans' (by simp)
  have hb2 : |fderiv ℝ (⇑μ.1) (z - b) b - fderiv ℝ (⇑μ.1) u b| ≤ ε * ‖b‖ := by
    rw [← sub_apply]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h2.le (norm_nonneg b))).trans' (by simp)
  rw [abs_le] at hb1 hb2 ⊢
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

end AhlbergHoffman.Ordinary.NormIncrementAux
