/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Ordinary limits are asymptotically linear: the norm difference along terminals tending to a contact

Source: Part I, Section 8 ("At fixed sites the difference of the two norms tends to
`f_s(y - x)` along the filter", by gradient continuity on the whole contact).

For a norm `μ` that is differentiable off `0`, a compact set `K` of unit vectors at which `μ` has the derivative `f`,
and terminals `z_n → K`:

* `tendsto_fderiv_toContact`: `Dμ(z_n - x) → f` for each fixed site `x` (continuity of `Dμ` off `0`, homogeneity of
  degree `0`, and compactness of `K`);
* `tendsto_norm_diff`: `μ(z_n - x) - μ(z_n - y) → f(y - x)` (the two convexity bounds
  `Dμ(z_n - y)(y - x) ≤ μ(z_n - x) - μ(z_n - y) ≤ Dμ(z_n - x)(y - x)` and the previous limit).
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ContactLimitLinearAux

/-- The displacement of a difference of lattice points. -/
theorem toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Translating a far site by a fixed vector moves its direction by at most `2 |x| / |a|`. -/
theorem dist_unitDir_sub_le {a x : ℤ × ℤ} (ha : a ≠ 0) :
    dist (unitDir (a - x)) (unitDir a) ≤ 2 * ‖toPlane x‖ / ‖toPlane a‖ := by
  have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (a - x)) (Shape.toPlane_ne_zero ha)
  have e : ‖toPlane (a - x) - toPlane a‖ = ‖toPlane x‖ := by
    rw [toPlane_sub, sub_sub_cancel_left, norm_neg]
  rw [e] at h
  rw [dist_eq_norm]
  unfold unitDir
  exact h

/-- The directions of `g n - x` and of `g n` are asymptotically equal when `g n → ∞`. -/
theorem tendsto_dist_unitDir_sub {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) (x : ℤ × ℤ) :
    Tendsto (fun n => dist (unitDir (g n - x)) (unitDir (g n))) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg
  have h0 : Tendsto (fun n => 2 * ‖toPlane x‖ / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h0
  filter_upwards [hg.eventually (Set.finite_singleton (0 : ℤ × ℤ)).compl_mem_cofinite] with n hn
  exact dist_unitDir_sub_le hn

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

/-- The derivative of a norm at a nonzero lattice point equals its derivative at the direction of that point. -/
theorem fderiv_toPlane_eq (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {w : ℤ × ℤ} (hw : toPlane w ≠ 0) :
    fderiv ℝ (⇑μ.1) (toPlane w) = fderiv ℝ (⇑μ.1) (unitDir w) := by
  unfold unitDir
  rw [fderiv_smul_eq μ hd hw (inv_pos.2 (norm_pos_iff.2 hw))]

/-- A thickening of `K` on which the derivative of `μ` is uniformly close to `f`, given that `μ` has the derivative
`f` at every point of the compact set `K` of nonzero vectors. -/
theorem exists_thickening_fderiv (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {K : Set Plane} (hK : IsCompact K) {f : Plane →L[ℝ] ℝ}
    (hKf : ∀ u ∈ K, u ≠ 0 ∧ fderiv ℝ (⇑μ.1) u = f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ v ∈ Metric.thickening η K, v ≠ 0 ∧ ‖fderiv ℝ (⇑μ.1) v - f‖ < δ := by
  have hcont := Convex.continuousOn_fderiv (μ := μ.1) μ.2 hd
  have hU : IsOpen ({x : Plane | x ≠ 0} ∩ fderiv ℝ (⇑μ.1) ⁻¹' Metric.ball f δ) :=
    hcont.isOpen_inter_preimage isOpen_ne Metric.isOpen_ball
  have hKU : K ⊆ {x : Plane | x ≠ 0} ∩ fderiv ℝ (⇑μ.1) ⁻¹' Metric.ball f δ := fun u hu =>
    ⟨(hKf u hu).1, by simpa [(hKf u hu).2] using hδ⟩
  obtain ⟨η, hη, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨η, hη, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hv
  exact ⟨h1, by simpa [dist_eq_norm] using h2⟩

/-- Along terminals `z_n → K` the derivative of `μ` at `z_n - x` tends to `f`, for every fixed site `x`. -/
theorem tendsto_fderiv_toContact (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {K : Set Plane} (hK : IsCompact K) {f : Plane →L[ℝ] ℝ}
    (hKf : ∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (toContact K)) (x : ℤ × ℤ) :
    Tendsto (fun n => fderiv ℝ (⇑μ.1) (toPlane (z n - x))) atTop (𝓝 f) := by
  obtain ⟨hcof, hdir⟩ := tendsto_inf.1 hz
  have hdir' : Tendsto (unitDir ∘ z) atTop (𝓝ˢ K) := tendsto_comap_iff.1 hdir
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hth⟩ := exists_thickening_fderiv μ hd hK
    (fun u hu => ⟨fun h0 => by simpa [h0] using (hKf u hu).1, (hKf u hu).2.fderiv⟩) hδ
  have h1 : ∀ᶠ n in atTop, unitDir (z n) ∈ Metric.thickening (η / 2) K :=
    hdir'.eventually (Metric.isOpen_thickening.mem_nhdsSet.2 (Metric.self_subset_thickening (half_pos hη) K))
  have h2 : ∀ᶠ n in atTop, dist (unitDir (z n - x)) (unitDir (z n)) < η / 2 :=
    (tendsto_dist_unitDir_sub hcof x).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, h2] with n h1 h2
  obtain ⟨u, hu, hu'⟩ := Metric.mem_thickening_iff.1 h1
  have hmem : unitDir (z n - x) ∈ Metric.thickening η K :=
    Metric.mem_thickening_iff.2 ⟨u, hu, by
      calc dist (unitDir (z n - x)) u ≤ dist (unitDir (z n - x)) (unitDir (z n)) + dist (unitDir (z n)) u :=
            dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add h2 hu'
        _ = η := add_halves η⟩
  obtain ⟨hne, hlt⟩ := hth _ hmem
  have hw : toPlane (z n - x) ≠ 0 := fun h => hne (by simp [unitDir, h])
  rw [dist_eq_norm, fderiv_toPlane_eq μ hd hw]
  exact hlt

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

/-- **The norm difference at fixed sites** (Part I, Section 8). Along terminals `z_n → K`, with `μ` having the
derivative `f` at every point of the compact set `K` of unit vectors,
`μ(z_n - x) - μ(z_n - y) → f(y - x)`. -/
theorem tendsto_norm_diff (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {K : Set Plane} (hK : IsCompact K) {f : Plane →L[ℝ] ℝ}
    (hKf : ∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (toContact K)) (x y : ℤ × ℤ) :
    Tendsto (fun n => μ.1 (toPlane (z n - x)) - μ.1 (toPlane (z n - y))) atTop
      (𝓝 (f (toPlane (y - x)))) := by
  have hX : Tendsto (fun n => fderiv ℝ (⇑μ.1) (toPlane (z n - x)) (toPlane (y - x))) atTop
      (𝓝 (f (toPlane (y - x)))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (toPlane (y - x))).continuous.tendsto f).comp
      (tendsto_fderiv_toContact μ hd hK hKf hz x)
  have hY : Tendsto (fun n => fderiv ℝ (⇑μ.1) (toPlane (z n - y)) (toPlane (y - x))) atTop
      (𝓝 (f (toPlane (y - x)))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (toPlane (y - x))).continuous.tendsto f).comp
      (tendsto_fderiv_toContact μ hd hK hKf hz y)
  have hcof := (tendsto_inf.1 hz).1
  have hfin : ∀ᶠ n in atTop, z n ≠ x ∧ z n ≠ y := by
    have h := hcof.eventually (((Set.finite_singleton x).union (Set.finite_singleton y)).compl_mem_cofinite)
    filter_upwards [h] with n hn
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hn
    exact hn
  have hseg : ∀ n, toPlane (y - x) = toPlane (z n - x) - toPlane (z n - y) := fun n => by
    simp only [toPlane_sub]
    abel
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hY hX ?_ ?_
  · filter_upwards [hfin] with n hn
    have hv : toPlane (z n - y) ≠ 0 := Shape.toPlane_ne_zero (sub_ne_zero.2 hn.2)
    rw [hseg n]
    exact fderiv_apply_sub_le μ hd hv
  · filter_upwards [hfin] with n hn
    have hw : toPlane (z n - x) ≠ 0 := Shape.toPlane_ne_zero (sub_ne_zero.2 hn.1)
    rw [hseg n]
    exact sub_le_fderiv_apply_sub μ hd hw

end AhlbergHoffman.Ordinary.ContactLimitLinearAux
