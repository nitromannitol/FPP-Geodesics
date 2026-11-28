/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.SupportLine

/-! # A strict interior support has only the corner's direction of contact -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

theorem apply_eq_coords (r : Plane →L[ℝ] ℝ) (x : Plane) :
    r x = r (toPlane (1, 0)) * x 0 + r (toPlane (0, 1)) * x 1 := by
  rw [← Convex.inner_grad, Convex.inner_eq, grad_apply_zero, grad_apply_one]

/-- Distinct functionals taking the value one at `p` separate every vector of the plane. -/
theorem eq_smul_of_support_evals {a b : Plane →L[ℝ] ℝ} {p u : Plane} {c : ℝ}
    (hab : a ≠ b) (hap : a p = 1) (hbp : b p = 1) (hau : a u = c) (hbu : b u = c) :
    u = c • p := by
  let a0 := a (toPlane (1, 0))
  let a1 := a (toPlane (0, 1))
  let b0 := b (toPlane (1, 0))
  let b1 := b (toPlane (0, 1))
  have hap' : a0 * p 0 + a1 * p 1 = 1 := (apply_eq_coords a p).symm.trans hap
  have hbp' : b0 * p 0 + b1 * p 1 = 1 := (apply_eq_coords b p).symm.trans hbp
  have hdet : a0 * b1 - a1 * b0 ≠ 0 := by
    intro hd
    apply hab
    apply normalMap_injective
    apply Complex.ext
    · change a0 = b0
      linear_combination b0 * hap' - a0 * hbp' + p 1 * hd
    · change a1 = b1
      linear_combination b1 * hap' - a1 * hbp' - p 0 * hd
  let v := u - c • p
  have hav : a v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul, hau, hap, mul_one, sub_self]
  have hbv : b v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul, hbu, hbp, mul_one, sub_self]
  have hav' : a0 * v 0 + a1 * v 1 = 0 := (apply_eq_coords a v).symm.trans hav
  have hbv' : b0 * v 0 + b1 * v 1 = 0 := (apply_eq_coords b v).symm.trans hbv
  have hv0 : v 0 = 0 := by
    have hh : (a0 * b1 - a1 * b0) * v 0 = 0 := by
      linear_combination b1 * hav' - a1 * hbv'
    exact (mul_eq_zero.mp hh).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have hh : (a0 * b1 - a1 * b0) * v 1 = 0 := by
      linear_combination a0 * hbv' - b0 * hav'
    exact (mul_eq_zero.mp hh).resolve_left hdet
  apply sub_eq_zero.mp
  change v = 0
  exact (Convex.eq_iff v 0).mpr ⟨hv0, hv1⟩

/-- A support in `supportInterior` is a strict convex combination of two
distinct supports at the same corner. -/
theorem exists_distinct_supports_openSegment {μ : PlaneNorm} {p : Plane}
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportInterior μ p) :
    ∃ a ∈ supportSet μ p, ∃ b ∈ supportSet μ p, a ≠ b ∧ r ∈ openSegment ℝ a b := by
  classical
  have hnot : ¬ ∀ a ∈ supportSet μ p, ∀ b ∈ supportSet μ p,
      r ∈ openSegment ℝ a b → a = r ∧ b = r := by
    intro h
    exact hr.2 (mem_extremePoints.mpr ⟨hr.1, h⟩)
  push Not at hnot
  obtain ⟨a, ha, b, hb, hseg, hne⟩ := hnot
  refine ⟨a, ha, b, hb, ?_, hseg⟩
  intro he
  subst b
  have hra : r = a := by simpa only [openSegment_same, mem_singleton_iff] using hseg
  subst r
  exact hne rfl rfl

theorem contactArc_eq_singleton_of_supportInterior {μ : PlaneNorm} {w : Plane}
    (hw : ‖w‖ = 1) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ supportInterior μ ((μ.1 w)⁻¹ • w)) : contactArc μ r = {w} := by
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw
    exact zero_ne_one hw
  have hμw := Convex.pos_of_ne_zero μ.2 hw0
  have hsupport := hr.1.1
  ext u
  constructor
  · intro hu
    obtain ⟨a, ha, b, hb, hab, s, t, hs, ht, hst, heq⟩ :=
      exists_distinct_supports_openSegment hr
    have haule := Convex.IsSupporting.le μ.2 ha.1 u
    have hbule := Convex.IsSupporting.le μ.2 hb.1 u
    have hrval : s * a u + t * b u = μ.1 u := by
      have hh := congrArg (fun q : Plane →L[ℝ] ℝ => q u) heq
      simpa only [add_apply, smul_apply, smul_eq_mul, ← hu.2] using hh
    have hsa : s * (a u - μ.1 u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr haule)
    have htb : t * (b u - μ.1 u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hbule)
    have hsum : s * (a u - μ.1 u) + t * (b u - μ.1 u) = 0 := by
      linear_combination hrval - (μ.1 u) * hst
    have hau : a u = μ.1 u := by
      have hbound : s * (a u - μ.1 u) = 0 := by linarith only [hsa, htb, hsum]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hbound).resolve_left hs.ne')
    have hbu : b u = μ.1 u := by
      have hbound : t * (b u - μ.1 u) = 0 := by linarith only [hsa, htb, hsum]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hbound).resolve_left ht.ne')
    have hueq := eq_smul_of_support_evals hab ha.2 hb.2 hau hbu
    have hupos : 0 < μ.1 u := Convex.pos_of_ne_zero μ.2 (by
      intro he
      have hunorm := hu.1
      rw [he, norm_zero] at hunorm
      exact zero_ne_one hunorm)
    have huform : u = (μ.1 u / μ.1 w) • w := by
      simpa only [smul_smul, div_eq_mul_inv] using hueq
    have hratio : μ.1 u / μ.1 w = 1 := by
      have hn := congrArg norm huform
      rw [hu.1, norm_smul, Real.norm_of_nonneg (div_pos hupos hμw).le, hw, mul_one] at hn
      exact hn.symm
    rw [hratio, one_smul] at huform
    exact mem_singleton_iff.mpr huform
  · intro hu
    rw [mem_singleton_iff] at hu
    subst u
    exact (mem_contactArc_iff_mem_supportSet hsupport hw).mpr hr.1

/-- The unit Euclidean direction determines a point of the norm's unit sphere uniquely. -/
theorem eq_normalized_of_unit_direction {μ : PlaneNorm} {p w : Plane}
    (hp : μ.1 p = 1) (hdir : ‖p‖⁻¹ • p = w) : p = (μ.1 w)⁻¹ • w := by
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  have hpn := norm_pos_iff.mpr hp0
  have hscale : μ.1 w = ‖p‖⁻¹ := by
    rw [← hdir, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpn, hp, mul_one]
  have he := congrArg (fun v : Plane => ‖p‖ • v) hdir
  rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul] at he
  rw [hscale, inv_inv]
  exact he

theorem unit_direction_ne_of_ne_normalized {μ : PlaneNorm} {p w : Plane}
    (hp : μ.1 p = 1) (hne : p ≠ (μ.1 w)⁻¹ • w) : ‖p‖⁻¹ • p ≠ w :=
  fun he => hne (eq_normalized_of_unit_direction hp he)

end AhlbergHoffman.A2.PartC.Barrier
