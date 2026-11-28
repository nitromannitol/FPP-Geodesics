/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCornerAuxOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue
public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Gaps of the slope set lie in the interior of one dual segment

Deterministic convex geometry for the gap structure of the slope set. Every supporting functional strictly inside a gap lies in
`I_p` for one boundary point `p`, and is not an endpoint of `I_p`, once the endpoints of every `I_p`
are known to lie in the set `D`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

/-- The coordinate along the line `{r p = 1}` of functionals. -/
noncomputable def gapLam (p : Plane) (s : Plane →L[ℝ] ℝ) : ℝ :=
  (slopeNormal s).im * p 0 - (slopeNormal s).re * p 1

theorem continuous_gapLam (p : Plane) : Continuous (gapLam p) := by
  unfold gapLam
  have := continuous_slopeNormal
  fun_prop

theorem slopeNormal_add_smul (α β : ℝ) (s t : Plane →L[ℝ] ℝ) :
    slopeNormal (α • s + β • t) = (α : ℂ) * slopeNormal s + (β : ℂ) * slopeNormal t := by
  apply Complex.ext <;> simp [slopeNormal]

theorem gapLam_add_smul (p : Plane) (α β : ℝ) (s t : Plane →L[ℝ] ℝ) :
    gapLam p (α • s + β • t) = α * gapLam p s + β * gapLam p t := by
  simp only [gapLam, slopeNormal_add_smul]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem normSq_pos_of_norm_eq_one {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1) :
    0 < p 0 ^ 2 + p 1 ^ 2 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have h := AhlbergHoffman.Convex.norm_sq_eq p
  have : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  nlinarith

theorem gapLam_det {p : Plane} {s t : Plane →L[ℝ] ℝ} (hs : s p = 1) (ht : t p = 1) :
    complexDet (slopeNormal s) (slopeNormal t) * (p 0 ^ 2 + p 1 ^ 2) =
      gapLam p t - gapLam p s := by
  rw [functional_apply_eq_slopeNormal] at hs ht
  unfold gapLam complexDet
  linear_combination ((slopeNormal t).im * p 0 - (slopeNormal t).re * p 1) * hs -
    ((slopeNormal s).im * p 0 - (slopeNormal s).re * p 1) * ht

theorem eq_of_gapLam_eq {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1) {s t : Plane →L[ℝ] ℝ}
    (hs : s p = 1) (ht : t p = 1) (h : gapLam p s = gapLam p t) : s = t := by
  by_contra hne
  have hdet := normal_det_ne_zero_of_common_value (m := 1) one_pos hs ht hne
  have := gapLam_det hs ht
  rw [h, sub_self] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hdet h0
  · exact (normSq_pos_of_norm_eq_one hp).ne' h0

theorem mem_supportSet_iff {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1) {r : Plane →L[ℝ] ℝ} :
    r ∈ supportSet μ p ↔ r p = 1 ∧ ∀ q, μ.1 q ≤ 1 → r q ≤ 1 :=
  ⟨fun h => ⟨h.2, h.1.choose_spec.2.2⟩, fun h => ⟨⟨p, hp, h.1, h.2⟩, h.1⟩⟩

theorem supportSet_combo {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1) {s t : Plane →L[ℝ] ℝ}
    (hs : s ∈ supportSet μ p) (ht : t ∈ supportSet μ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hab : α + β = 1) : α • s + β • t ∈ supportSet μ p := by
  rw [mem_supportSet_iff hp] at hs ht ⊢
  refine ⟨by simp [hs.1, ht.1, hab], fun q hq => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hs.2 q hq) hα
  have h2 := mul_le_mul_of_nonneg_left (ht.2 q hq) hβ
  linarith

theorem extreme_of_gapLam_min {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {e : Plane →L[ℝ] ℝ} (he : e ∈ supportSet μ p)
    (hmin : ∀ s ∈ supportSet μ p, gapLam p e ≤ gapLam p s) :
    e ∈ (supportSet μ p).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨he, fun x hx y hy hseg => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
  have hlam := gapLam_add_smul p α β x y
  rw [hcomb] at hlam
  have hx' := hmin x hx
  have hy' := hmin y hy
  have h3 : α * gapLam p e + β * gapLam p e = gapLam p e := by
    rw [← add_mul, hαβ, one_mul]
  have hxe : gapLam p x = gapLam p e := by
    by_contra h
    have hlt := lt_of_le_of_ne hx' (Ne.symm h)
    nlinarith [mul_pos hα (sub_pos.2 hlt), mul_nonneg hβ.le (sub_nonneg.2 hy')]
  have hye : gapLam p y = gapLam p e := by
    by_contra h
    have hlt := lt_of_le_of_ne hy' (Ne.symm h)
    nlinarith [mul_pos hβ (sub_pos.2 hlt), mul_nonneg hα.le (sub_nonneg.2 hx')]
  exact ⟨eq_of_gapLam_eq hp hx.2 he.2 hxe, eq_of_gapLam_eq hp hy.2 he.2 hye⟩

theorem extreme_of_gapLam_max {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {e : Plane →L[ℝ] ℝ} (he : e ∈ supportSet μ p)
    (hmax : ∀ s ∈ supportSet μ p, gapLam p s ≤ gapLam p e) :
    e ∈ (supportSet μ p).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨he, fun x hx y hy hseg => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
  have hlam := gapLam_add_smul p α β x y
  rw [hcomb] at hlam
  have hx' := hmax x hx
  have hy' := hmax y hy
  have h3 : α * gapLam p e + β * gapLam p e = gapLam p e := by
    rw [← add_mul, hαβ, one_mul]
  have hxe : gapLam p x = gapLam p e := by
    by_contra h
    have hlt := lt_of_le_of_ne hx' h
    nlinarith [mul_pos hα (sub_pos.2 hlt), mul_nonneg hβ.le (sub_nonneg.2 hy')]
  have hye : gapLam p y = gapLam p e := by
    by_contra h
    have hlt := lt_of_le_of_ne hy' h
    nlinarith [mul_pos hβ (sub_pos.2 hlt), mul_nonneg hα.le (sub_nonneg.2 hx')]
  exact ⟨eq_of_gapLam_eq hp hx.2 he.2 hxe, eq_of_gapLam_eq hp hy.2 he.2 hye⟩

theorem exists_supporting_innerSL (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ h : ℝ, 0 < h ∧ IsSupporting μ (h⁻¹ • innerSL ℝ u) := by
  have hμ := μ.2
  have hK := AhlbergHoffman.Convex.isCompact_unitBall (μ := μ.1) hμ
  have hne : ({q : Plane | μ.1 q ≤ 1}).Nonempty := ⟨0, by simp⟩
  obtain ⟨p, hpB, hmax⟩ := hK.exists_isMaxOn hne (innerSL ℝ u).continuous.continuousOn
  have hpB' : μ.1 p ≤ 1 := hpB
  have hmax' : ∀ q, μ.1 q ≤ 1 → inner ℝ u q ≤ inner ℝ u p := fun q hq => by
    have := hmax (show q ∈ {q : Plane | μ.1 q ≤ 1} from hq)
    simpa [innerSL_apply_apply] using this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hμa := AhlbergHoffman.Convex.pos_of_ne_zero hμ hu0
  have hhpos : 0 < inner ℝ u p := by
    have hq : μ.1 ((μ.1 u)⁻¹ • u) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμa, inv_mul_cancel₀ hμa.ne']
    have := hmax' _ hq
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu] at this
    have h' : 0 < (μ.1 u)⁻¹ * 1 ^ 2 := by positivity
    linarith
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hhpos
  have hμp := AhlbergHoffman.Convex.pos_of_ne_zero hμ hp0
  have hp1 : μ.1 p = 1 := by
    refine le_antisymm hpB' ?_
    have hq : μ.1 ((μ.1 p)⁻¹ • p) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμp, inv_mul_cancel₀ hμp.ne']
    have := hmax' _ hq
    rw [inner_smul_right] at this
    by_contra hlt
    push Not at hlt
    have h2 : inner ℝ u p < (μ.1 p)⁻¹ * inner ℝ u p := by
      rw [lt_inv_mul_iff₀ hμp]
      nlinarith
    linarith
  refine ⟨inner ℝ u p, hhpos, ⟨p, hp1, ?_, fun q hq => ?_⟩⟩
  · simp [innerSL_apply_apply, inv_mul_cancel₀ hhpos.ne']
  · have := hmax' q hq
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hhpos, mul_one]
    exact this

theorem exists_supporting_arg (μ : PlaneNorm) {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    ∃ r : Plane →L[ℝ] ℝ, IsSupporting μ r ∧ (slopeNormal r).arg = θ := by
  let u : Plane := !₂[Real.cos θ, Real.sin θ]
  have hu : ‖u‖ = 1 := by
    have h := AhlbergHoffman.Convex.norm_sq_eq u
    have h0 : u 0 = Real.cos θ := by simp [u]
    have h1 : u 1 = Real.sin θ := by simp [u]
    rw [h0, h1, Real.cos_sq_add_sin_sq] at h
    have := norm_nonneg u
    nlinarith
  obtain ⟨c, hc, hρ⟩ := exists_supporting_innerSL μ hu
  refine ⟨c⁻¹ • innerSL ℝ u, hρ, ?_⟩
  have hsn : slopeNormal (c⁻¹ • innerSL ℝ u) = ((c⁻¹ : ℝ) : ℂ) *
      (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [slopeNormal, innerSL_apply_apply, AhlbergHoffman.Convex.inner_eq, u, toPlane,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hsn, Complex.arg_real_mul _ (inv_pos.mpr hc)]
  exact Complex.arg_cos_add_sin_mul_I hθ

theorem exists_slopeCCW_between {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a)
    (hb : IsSupporting μ b) (hab : a ≠ b) :
    ∃ r : Plane →L[ℝ] ℝ, IsSupporting μ r ∧ SlopeCCW a r b := by
  have hna := slopeNormal_ne_zero_of_supporting ha
  have hnb := slopeNormal_ne_zero_of_supporting hb
  have hne : (slopeNormal a).arg ≠ (slopeNormal b).arg := fun h =>
    hab (supporting_eq_of_slopeNormal_arg_eq ha hb h)
  have hα := Complex.neg_pi_lt_arg (slopeNormal a)
  have hα' := Complex.arg_le_pi (slopeNormal a)
  have hβ := Complex.neg_pi_lt_arg (slopeNormal b)
  have hβ' := Complex.arg_le_pi (slopeNormal b)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr, hrarg⟩ := exists_supporting_arg μ
      (θ := ((slopeNormal a).arg + (slopeNormal b).arg) / 2) ⟨by linarith, by linarith⟩
    have k1 : (slopeNormal a).arg < (slopeNormal r).arg := by rw [hrarg]; linarith
    have k2 : (slopeNormal r).arg < (slopeNormal b).arg := by rw [hrarg]; linarith
    exact ⟨r, hr, hna, slopeNormal_ne_zero_of_supporting hr, hnb, Or.inl ⟨k1, k2⟩⟩
  · obtain ⟨r, hr, hrarg⟩ := exists_supporting_arg μ
      (θ := ((slopeNormal b).arg - Real.pi) / 2) ⟨by linarith, by linarith [Real.pi_pos]⟩
    have k1 : (slopeNormal r).arg < (slopeNormal b).arg := by
      rw [hrarg]; linarith [Real.pi_pos]
    exact ⟨r, hr, hna, slopeNormal_ne_zero_of_supporting hr, hnb, Or.inr (Or.inl ⟨k1, h⟩)⟩

end AhlbergHoffman.A2.PartA
