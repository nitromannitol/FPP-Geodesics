/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Trap.Shift

/-!
# The gradients along an arm tend to the supporting form: geometry and filters

Source: Part I, Sections 12 and 13 ((12.1), the slope is the limit of the
gradients at the outgoing vertices).

For a norm `μ` that is differentiable off `0`, a supporting form `ρ` and an injective arm `g : ℕ → ℤ × ℤ` whose
accumulation directions lie in the contact arc of `ρ`:

* `eventually_unitDir_mem`: the normalized points of an escaping path are eventually in every open set containing
  its accumulation directions (compactness of the unit circle);
* `tendsto_fderiv_sub`: `Dμ(g n - x) → ρ` for every fixed site `x` (continuity of `Dμ` off `0`, homogeneity of
  degree `0`, compactness of the contact arc, and `Dμ = ρ` on the contact arc);
* `tendsto_fderiv_neg_sub`: the backward arm, by evenness of `μ`: if the accumulation directions lie in the contact
  arc of `-ρ`, then `Dμ(-(g n - x)) → ρ`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.GradientAlongLineAux

/-- An injective path escapes every finite set. -/
theorem tendsto_cofinite_of_injective {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) :
    Tendsto g atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact hg.tendsto_cofinite

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- The normalized points of an escaping path are eventually in every open set containing its accumulation
directions. -/
theorem eventually_unitDir_mem {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {U : Set Plane}
    (hU : IsOpen U) (hdir : dir g ⊆ U) : ∀ᶠ n in atTop, unitDir (g n) ∈ U := by
  by_contra hcon
  have hnz : ∀ᶠ n in atTop, g n ≠ 0 := hg.eventually (Set.finite_singleton (0 : ℤ × ℤ)).compl_mem_cofinite
  have hfreq : ∃ᶠ n in atTop, unitDir (g n) ∈ Metric.sphere (0 : Plane) 1 \ U := by
    rw [Filter.not_eventually] at hcon
    exact (hcon.and_eventually hnz).mono fun n hn =>
      ⟨mem_sphere_zero_iff_norm.2 (norm_unitDir_eq_one hn.2), hn.1⟩
  obtain ⟨w, hw, hcl⟩ := ((isCompact_sphere (0 : Plane) 1).diff hU).exists_mapClusterPt_of_frequently hfreq
  exact hw.2 (hdir ⟨mem_sphere_zero_iff_norm.1 hw.1, hcl⟩)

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
  have hs := (Convex.isSupportAt_iff (μ := μ.1) μ.2).1
    (Convex.isSupportAt_fderiv (μ := μ.1) μ.2 hx (hd x hx))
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

/-- The derivative of a norm is odd: `Dμ(-v) = -Dμ(v)` at a nonzero point (evenness of `μ`). -/
theorem fderiv_neg_eq (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {v : Plane} (hv : v ≠ 0) : fderiv ℝ (⇑μ.1) (-v) = -fderiv ℝ (⇑μ.1) v := by
  have h1 : HasFDerivAt (⇑μ.1) (fderiv ℝ (⇑μ.1) (-v)) (-v) := (hd (-v) (neg_ne_zero.2 hv)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Plane => μ.1 (-x))
      ((fderiv ℝ (⇑μ.1) (-v)).comp (-ContinuousLinearMap.id ℝ Plane)) v :=
    h1.comp v (hasFDerivAt_id v).neg
  have h3 : (fun x : Plane => μ.1 (-x)) = ⇑μ.1 := funext fun x => map_neg_eq_map _ _
  rw [h3] at h2
  rw [h2.fderiv]
  ext x
  simp

/-- The negative of a supporting form is a supporting form (evenness of `μ`). -/
theorem isSupporting_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) : IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := hρ
  refine ⟨-p, by rwa [map_neg_eq_map], by simpa using hp2, fun q hq => ?_⟩
  have := hp3 (-q) (by rwa [map_neg_eq_map])
  simpa using this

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

/-- Along an escaping arm whose accumulation directions lie in the contact arc of the supporting form `ρ`, the
derivative of `μ` at `g n - x` tends to `ρ`, for every fixed site `x`. -/
theorem tendsto_fderiv_sub (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hdir : dir g ⊆ contactArc μ ρ) (x : ℤ × ℤ) :
    Tendsto (fun n => fderiv ℝ (⇑μ.1) (toPlane (g n - x))) atTop (𝓝 ρ) := by
  have hKc : IsClosed (contactArc μ ρ) := Convex.isClosed_contactArc (μ := μ.1) ρ
  have hK : IsCompact (contactArc μ ρ) :=
    (isCompact_sphere (0 : Plane) 1).of_isClosed_subset hKc fun u hu => mem_sphere_zero_iff_norm.2 hu.1
  have hKf : ∀ u ∈ contactArc μ ρ, u ≠ 0 ∧ fderiv ℝ (⇑μ.1) u = ρ := by
    intro u hu
    have hu0 : u ≠ 0 := fun h0 => by simpa [h0] using hu.1
    exact ⟨hu0, ((Convex.isSupportAt_of_mem_contactArc hρ hu).eq_fderiv μ.2 (hd u hu0)).symm⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hth⟩ := exists_thickening_fderiv μ hd hK hKf hδ
  have h1 : ∀ᶠ n in atTop, unitDir (g n) ∈ Metric.thickening (η / 2) (contactArc μ ρ) :=
    eventually_unitDir_mem hg Metric.isOpen_thickening
      (hdir.trans (Metric.self_subset_thickening (half_pos hη) _))
  have h2 : ∀ᶠ n in atTop, dist (unitDir (g n - x)) (unitDir (g n)) < η / 2 :=
    (tendsto_dist_unitDir_sub hg x).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, h2] with n h1 h2
  obtain ⟨u, hu, hu'⟩ := Metric.mem_thickening_iff.1 h1
  have hmem : unitDir (g n - x) ∈ Metric.thickening η (contactArc μ ρ) :=
    Metric.mem_thickening_iff.2 ⟨u, hu, by
      calc dist (unitDir (g n - x)) u
          ≤ dist (unitDir (g n - x)) (unitDir (g n)) + dist (unitDir (g n)) u := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add h2 hu'
        _ = η := add_halves η⟩
  obtain ⟨hne, hlt⟩ := hth _ hmem
  have hw : toPlane (g n - x) ≠ 0 := fun h => hne (by simp [unitDir, h])
  rw [dist_eq_norm, fderiv_toPlane_eq μ hd hw]
  exact hlt

/-- The backward arm: if the accumulation directions of the escaping path `g` lie in the contact arc of `-ρ`, the
derivative of `μ` at `-(g n - x)` tends to `ρ`, for every fixed site `x`. -/
theorem tendsto_fderiv_neg_sub (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hdir : dir g ⊆ contactArc μ (-ρ)) (x : ℤ × ℤ) :
    Tendsto (fun n => fderiv ℝ (⇑μ.1) (-toPlane (g n - x))) atTop (𝓝 ρ) := by
  have h := (tendsto_fderiv_sub μ hd (isSupporting_neg hρ) hg hdir x).neg
  rw [neg_neg] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually (Set.finite_singleton x).compl_mem_cofinite] with n hn
  exact (fderiv_neg_eq μ hd (Shape.toPlane_ne_zero (sub_ne_zero.2 hn))).symm

end AhlbergHoffman.Ordinary.GradientAlongLineAux
