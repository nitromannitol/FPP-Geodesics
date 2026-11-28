/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CornerApproximationAux
public import AhlbergHoffman.Infra.Convex.Chart

/-!
# Planar geometry for the smooth approximation of a corner endpoint

Fix a unit vector `u`, write `e = rot u` and `f s = μ (u + s e)` (a convex function). A supporting form
at `x = u + t e` is determined by its values on the frame `u, e`; at a differentiability point `t` of
`f` its value on `e` is `f'(t)`. If `f` is differentiable at points `t n → 0` with `f'(t n) → c`,
the unit vectors `x n / ‖x n‖` are smooth directions tending to `u` whose unique supporting forms
converge to any supporting form `r` at `u` with `r e = c`. An extreme point `r` of `I_u` has `r e` equal
to the left or right derivative of `f` at `0`.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

/-- `u, rot u` is an orthonormal frame for a unit vector `u`. -/
theorem smoothApprox_frame {u : Plane} (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![u, AhlbergHoffman.Convex.rot u] := by
  have hrot : ‖AhlbergHoffman.Convex.rot u‖ = 1 := by
    have h := AhlbergHoffman.Convex.inner_rot_rot u
    rw [real_inner_self_eq_norm_sq, hu] at h
    nlinarith [norm_nonneg (AhlbergHoffman.Convex.rot u)]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [AhlbergHoffman.Convex.inner_self_rot, AhlbergHoffman.Convex.inner_rot_self, hu, hrot]

theorem smoothApprox_ne_zero {u : Plane} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

theorem smoothApprox_pos (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1) : 0 < μ.1 u :=
  AhlbergHoffman.Convex.pos_of_ne_zero μ.2 (smoothApprox_ne_zero hu)

/-- Rescaling a nonzero point does not change its normalisation to the unit sphere of `μ`. -/
theorem smoothApprox_normalize (μ : PlaneNorm) (y : Plane) {c : ℝ} (hc : 0 < c) :
    (μ.1 (c • y))⁻¹ • (c • y) = (μ.1 y)⁻¹ • y := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

theorem smoothApprox_mu_normalize (μ : PlaneNorm) {y : Plane} (hy : y ≠ 0) :
    μ.1 ((μ.1 y)⁻¹ • y) = 1 := by
  have hpos := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hy
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- The supporting forms at the normalisation of `y` are the forms supporting in the direction `y`. -/
theorem smoothApprox_mem_supportSet_iff (μ : PlaneNorm) {y : Plane} (hy : y ≠ 0)
    (ρ : Plane →L[ℝ] ℝ) :
    ρ ∈ supportSet μ ((μ.1 y)⁻¹ • y) ↔ AhlbergHoffman.Convex.IsSupportAt μ.1 ρ y := by
  have hpos := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hy
  constructor
  · rintro ⟨hs, h1⟩
    refine ⟨(AhlbergHoffman.Convex.le_iff_forall_le μ.2).2 (fun q => AhlbergHoffman.Convex.IsSupporting.le μ.2 hs q), ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_eq_one₀ hpos.ne'] at h1
    exact h1.symm
  · intro h
    refine ⟨AhlbergHoffman.Convex.IsSupportAt.isSupporting μ.2 hy h, ?_⟩
    rw [map_smul, smul_eq_mul, h.2, inv_mul_cancel₀ hpos.ne']

/-- Facts on a supporting form `r ∈ I_u`. -/
theorem smoothApprox_support_facts (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportSet μ ((μ.1 u)⁻¹ • u)) :
    AhlbergHoffman.Convex.IsSupportAt μ.1 r u :=
  (smoothApprox_mem_supportSet_iff μ (smoothApprox_ne_zero hu) r).1 hr

/-- The supporting forms at a point `x n` of the chart have the value `f'(t)` on the frame vector. -/
theorem smoothApprox_value_rot (μ : PlaneNorm) (u : Plane) {σ : Plane →L[ℝ] ℝ} {t : ℝ}
    (hσ : AhlbergHoffman.Convex.IsSupportAt μ.1 σ (u + t • AhlbergHoffman.Convex.rot u))
    (hd : DifferentiableAt ℝ (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) t) :
    σ (AhlbergHoffman.Convex.rot u) =
      deriv (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) t := by
  set e := AhlbergHoffman.Convex.rot u
  set f : ℝ → ℝ := fun s => μ.1 (u + s • e) with hf
  have hmin : IsLocalMin (fun s : ℝ => f s - σ e * s) t := Filter.Eventually.of_forall fun s => by
    have h1 := hσ.le μ.2 (u + s • e)
    have h2 := hσ.2
    simp only [hf]
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [map_add, map_smul, smul_eq_mul] at h2
    linarith
  have hd' : HasDerivAt (fun s : ℝ => f s - σ e * s) (deriv f t - σ e) t := by
    have := hd.hasDerivAt.sub ((hasDerivAt_id t).const_mul (σ e))
    simp only [mul_one] at this
    exact this
  have := hmin.hasDerivAt_eq_zero hd'
  linarith

/-- The form with prescribed values `a, b` on the frame `u, rot u`. -/
noncomputable def smoothApproxForm (u : Plane) (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • innerSL ℝ u + b • innerSL ℝ (AhlbergHoffman.Convex.rot u)

theorem smoothApprox_eq_form {u : Plane} (hu : ‖u‖ = 1) (τ : Plane →L[ℝ] ℝ) :
    τ = smoothApproxForm u (τ u) (τ (AhlbergHoffman.Convex.rot u)) := by
  ext q
  rw [AhlbergHoffman.Convex.frame_apply (smoothApprox_frame hu) τ q]
  simp only [smoothApproxForm, add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

theorem smoothApprox_continuous_form (u : Plane) :
    Continuous fun p : ℝ × ℝ => smoothApproxForm u p.1 p.2 :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- **Smooth directions from differentiability points of the section.** -/
theorem smoothApprox_main (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1)
    {r : Plane →L[ℝ] ℝ} (hr : AhlbergHoffman.Convex.IsSupportAt μ.1 r u)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hd : ∀ n, DifferentiableAt ℝ
      (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) (t n))
    (hlim : Tendsto (fun n => deriv
      (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) (t n)) atTop
      (𝓝 (r (AhlbergHoffman.Convex.rot u)))) :
    ∃ (v : ℕ → Plane) (s : ℕ → Plane →L[ℝ] ℝ), (∀ n, IsSmoothDirection μ (v n)) ∧
      (∀ n, supportSet μ ((μ.1 (v n))⁻¹ • v n) = {s n}) ∧ Tendsto v atTop (𝓝 u) ∧
      Tendsto s atTop (𝓝 r) := by
  set e := AhlbergHoffman.Convex.rot u with he_def
  have hfr : Orthonormal ℝ ![u, e] := smoothApprox_frame hu
  set f : ℝ → ℝ := fun s => μ.1 (u + s • e) with hf
  set x : ℕ → Plane := fun n => u + t n • e with hx
  have hx0 : ∀ n, x n ≠ 0 := fun n h => by
    have := AhlbergHoffman.Convex.inner_fst_line hfr (t n)
    have h' : u + t n • e = 0 := h
    rw [h', inner_zero_right] at this
    exact zero_ne_one this
  have hex : ∀ n, ∃ σ, AhlbergHoffman.Convex.IsSupportAt μ.1 σ (x n) := fun n =>
    AhlbergHoffman.Convex.exists_isSupportAt μ.2 (hx0 n)
  choose s hs using hex
  have hval : ∀ n, s n e = deriv f (t n) := fun n => smoothApprox_value_rot μ u (hs n) (hd n)
  have hvalu : ∀ n, s n u = μ.1 (x n) - t n * deriv f (t n) := fun n => by
    have h := (hs n).2
    have h' : s n (u + t n • e) = μ.1 (u + t n • e) := h
    rw [map_add, map_smul, smul_eq_mul, hval n] at h'
    linarith
  have huniq : ∀ n σ, AhlbergHoffman.Convex.IsSupportAt μ.1 σ (x n) → σ = s n := fun n σ hσ => by
    rw [smoothApprox_eq_form hu σ, smoothApprox_eq_form hu (s n),
      smoothApprox_value_rot μ u hσ (hd n), hval n]
    have h1 : σ u = s n u := by
      have a1 := hσ.2
      have a2 := (hs n).2
      have a1' : σ (u + t n • e) = μ.1 (u + t n • e) := a1
      have a2' : s n (u + t n • e) = μ.1 (u + t n • e) := a2
      rw [map_add, map_smul, smul_eq_mul, smoothApprox_value_rot μ u hσ (hd n)] at a1'
      rw [map_add, map_smul, smul_eq_mul, hval n] at a2'
      linarith
    rw [h1]
  set v : ℕ → Plane := fun n => ‖x n‖⁻¹ • x n with hv
  have hsupp : ∀ n, supportSet μ ((μ.1 (v n))⁻¹ • v n) = {s n} := fun n => by
    have hc : 0 < ‖x n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hx0 n))
    rw [hv]
    simp only
    rw [smoothApprox_normalize μ (x n) hc]
    ext ρ
    rw [smoothApprox_mem_supportSet_iff μ (hx0 n) ρ, mem_singleton_iff]
    exact ⟨huniq n ρ, fun h => h ▸ hs n⟩
  have hxlim : Tendsto x atTop (𝓝 u) := by
    have h : Tendsto (fun n => u + t n • e) atTop (𝓝 (u + (0 : ℝ) • e)) :=
      tendsto_const_nhds.add (ht.smul_const e)
    simpa using h
  have hdlim : Tendsto (fun n => deriv f (t n)) atTop (𝓝 (r e)) := hlim
  refine ⟨v, s, fun n => ?_, hsupp, ?_, ?_⟩
  · have hnorm : ‖v n‖ = 1 := by
      have hn : ‖x n‖ ≠ 0 := norm_ne_zero_iff.2 (hx0 n)
      simp only [hv, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hn
    have hv0 : v n ≠ 0 := fun h => by
      rw [h, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact ⟨hnorm, smoothApprox_mu_normalize μ hv0, s n, hsupp n⟩
  · have hc : ContinuousAt (fun y : Plane => ‖y‖⁻¹ • y) u :=
      (continuous_norm.continuousAt.inv₀ (by simp [hu])).smul continuousAt_id
    have h := hc.tendsto.comp hxlim
    have h0 : ‖u‖⁻¹ • u = u := by simp [hu]
    simp only [h0] at h
    exact h
  · have hμx : Tendsto (fun n => μ.1 (x n)) atTop (𝓝 (μ.1 u)) :=
      ((AhlbergHoffman.Convex.continuous_seminorm μ.1).tendsto u).comp hxlim
    have hs1 : Tendsto (fun n => s n u) atTop (𝓝 (r u)) := by
      have h : Tendsto (fun n => μ.1 (x n) - t n * deriv f (t n)) atTop
          (𝓝 (μ.1 u - 0 * r e)) := hμx.sub (ht.mul hdlim)
      rw [zero_mul, sub_zero, ← hr.2] at h
      exact h.congr fun n => (hvalu n).symm
    have hs2 : Tendsto (fun n => s n e) atTop (𝓝 (r e)) := hdlim.congr fun n => (hval n).symm
    have hpair : Tendsto (fun n => (s n u, s n e)) atTop (𝓝 (r u, r e)) := hs1.prodMk_nhds hs2
    have h := ((smoothApprox_continuous_form u).tendsto (r u, r e)).comp hpair
    have hsf : ∀ n, smoothApproxForm u (s n u) (s n e) = s n := fun n =>
      (smoothApprox_eq_form hu (s n)).symm
    have hrf : smoothApproxForm u (r u) (r e) = r := (smoothApprox_eq_form hu r).symm
    simp only [Function.comp_def, hsf, hrf] at h
    exact h

/-- An extreme point `r` of `I_u` takes on `rot u` the value of the right or of the left derivative of
the convex section `s ↦ μ (u + s • rot u)` at `0`. -/
theorem smoothApprox_endpoint_cases (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ) :
    r (AhlbergHoffman.Convex.rot u) =
        derivWithin (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) (Ioi 0) 0 ∨
      r (AhlbergHoffman.Convex.rot u) =
        derivWithin (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) (Iio 0) 0 := by
  have hu0 := smoothApprox_ne_zero hu
  set e := AhlbergHoffman.Convex.rot u with he
  set L := derivWithin (fun s : ℝ => μ.1 (u + s • e)) (Iio 0) 0 with hL
  set R := derivWithin (fun s : ℝ => μ.1 (u + s • e)) (Ioi 0) 0 with hR
  have hrs := (mem_extremePoints.1 hr).1
  have hsupp := smoothApprox_support_facts μ hu hrs
  obtain ⟨hLc, hcR⟩ := AhlbergHoffman.Convex.le_of_subgrad
    (AhlbergHoffman.Convex.subgrad_of_isSupportAt μ.2 hsupp)
  by_contra hcon
  push Not at hcon
  have hcR' : r e < R := lt_of_le_of_ne hcR hcon.1
  have hLc' : L < r e := lt_of_le_of_ne hLc (Ne.symm hcon.2)
  have hε : 0 < min (r e - L) (R - r e) := lt_min (by linarith) (by linarith)
  set ε := min (r e - L) (R - r e) with hεdef
  have hε1 : ε ≤ r e - L := min_le_left _ _
  have hε2 : ε ≤ R - r e := min_le_right _ _
  have hmem : ∀ c, L ≤ c → c ≤ R →
      AhlbergHoffman.Convex.supp μ.1 u c ∈ supportSet μ ((μ.1 u)⁻¹ • u) := fun c h1 h2 =>
    (smoothApprox_mem_supportSet_iff μ hu0 _).2
      (AhlbergHoffman.Convex.isSupportAt_supp μ.2 hu0 (AhlbergHoffman.Convex.subgrad_of_le h1 h2))
  have hm1 := hmem (r e - ε) (by linarith) (by linarith)
  have hm2 := hmem (r e + ε) (by linarith) (by linarith)
  have hr_eq : r = AhlbergHoffman.Convex.supp μ.1 u (r e) :=
    AhlbergHoffman.Convex.eq_supp hu0 hsupp.2
  have hmid : (1 / 2 : ℝ) • AhlbergHoffman.Convex.supp μ.1 u (r e - ε) +
      (1 / 2 : ℝ) • AhlbergHoffman.Convex.supp μ.1 u (r e + ε) = r := by
    refine Eq.trans ?_ hr_eq.symm
    ext q
    simp only [add_apply, smul_apply, AhlbergHoffman.Convex.supp_apply, smul_eq_mul]
    ring
  have hseg : r ∈ openSegment ℝ (AhlbergHoffman.Convex.supp μ.1 u (r e - ε))
      (AhlbergHoffman.Convex.supp μ.1 u (r e + ε)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have h1 := ((mem_extremePoints.1 hr).2 _ hm1 _ hm2 hseg).1
  have h2 := congrArg (fun τ : Plane →L[ℝ] ℝ => τ e) h1
  simp only [he, AhlbergHoffman.Convex.supp_apply_rot hu0] at h2
  linarith

end AhlbergHoffman.A2.Prescribed
