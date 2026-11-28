/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerGeometry
public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Gap dichotomy: test vector and segment order

A gap `(a, b)` between supporting functionals with `-a` in the slope set has a lattice test vector
on which `b - a` is positive, and every supporting functional `a + t (b - a)` with `0 < t < 1` lies
strictly counterclockwise between `a` and `b`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

/-- Two positive normal determinants give the strict cyclic order of nonzero complex numbers, if
the outer two are not positively proportional. -/
theorem argCCW_of_pos_dets {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : 0 < complexDet x y) (h2 : 0 < complexDet y z)
    (hxz : ∀ c : ℝ, 0 < c → z ≠ (c : ℂ) * x) : ArgCCW x y z := by
  have hpos (u : ℂ) (hu : u ≠ 0) : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm (u : ℂ) (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos u hu).ne']
  have hdet {a b : ℂ} (ha : 0 < complexDet a b) :
      0 ≤ complexDet (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) := by
    rw [complexDet_smul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (inv_nonneg.mpr (norm_nonneg _))) ha.le
  have hne {a b : ℂ} (ha : 0 < complexDet a b) :
      ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b := by
    intro he
    have h0 : complexDet (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = 0 := by
      rw [← he]; simp [complexDet]; ring
    rw [complexDet_smul] at h0
    have : 0 < ‖a‖⁻¹ * ‖b‖⁻¹ * complexDet a b := by
      have : a ≠ 0 := by rintro rfl; simp [complexDet] at ha
      have : b ≠ 0 := by rintro rfl; simp [complexDet] at ha
      positivity
    linarith
  have hne13 : ‖x‖⁻¹ • x ≠ ‖z‖⁻¹ • z := by
    intro he
    apply hxz (‖z‖ * ‖x‖⁻¹) (mul_pos (hpos z hz) (inv_pos.mpr (hpos x hx)))
    have h' : (‖x‖⁻¹ : ℂ) * x = (‖z‖⁻¹ : ℂ) * z := by
      simpa only [Complex.real_smul, Complex.ofReal_inv] using he
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (hpos z hz).ne'
    calc z = (‖z‖ : ℂ) * ((‖z‖⁻¹ : ℂ) * z) := by field_simp
      _ = _ := by rw [← h']; push_cast; ring
  have ho := argCCW_of_two_nonneg_dets (hnorm x hx) (hnorm y hy) (hnorm z hz)
    (hne h1) (hne h2) hne13 (hdet h1) (hdet h2)
  exact (argCCW_pos_smul_iff (inv_pos.mpr (hpos x hx)) (inv_pos.mpr (hpos y hy))
    (inv_pos.mpr (hpos z hz))).mp ho

theorem slopeNormal_neg (a : Plane →L[ℝ] ℝ) : slopeNormal (-a) = -slopeNormal a := by
  apply Complex.ext <;> simp [slopeNormal]

theorem theoremC_slopeNormal_add_smul (a b : Plane →L[ℝ] ℝ) (t : ℝ) :
    slopeNormal (a + t • (b - a)) = (1 - t : ℝ) • slopeNormal a + t • slopeNormal b := by
  apply Complex.ext <;> simp [slopeNormal] <;> ring

theorem complexDet_slopeNormal_apply (a b : Plane →L[ℝ] ℝ) (t : ℝ) :
    complexDet (slopeNormal a) (slopeNormal (a + t • (b - a))) =
      t * complexDet (slopeNormal a) (slopeNormal b) := by
  rw [theoremC_slopeNormal_add_smul]
  simp only [complexDet, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem complexDet_slopeNormal_apply' (a b : Plane →L[ℝ] ℝ) (t : ℝ) :
    complexDet (slopeNormal (a + t • (b - a))) (slopeNormal b) =
      (1 - t) * complexDet (slopeNormal a) (slopeNormal b) := by
  rw [theoremC_slopeNormal_add_smul]
  simp only [complexDet, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Two functionals with the same value `1` at a point and parallel normals coincide. -/
theorem eq_of_det_eq_zero_common_value {a b : Plane →L[ℝ] ℝ} {p : Plane}
    (ha : a p = 1) (hb : b p = 1) (hd : complexDet (slopeNormal a) (slopeNormal b) = 0) :
    a = b := by
  apply slopeNormal_injective
  have h₁ := functional_apply_eq_slopeNormal a p
  have h₂ := functional_apply_eq_slopeNormal b p
  rw [ha] at h₁
  rw [hb] at h₂
  simp only [complexDet] at hd
  apply Complex.ext
  · linear_combination (-((slopeNormal b).re - (slopeNormal a).re) - (slopeNormal a).re) * h₁
      + (slopeNormal a).re * h₂ + (p 1) * hd
  · linear_combination (-((slopeNormal b).im - (slopeNormal a).im) - (slopeNormal a).im) * h₁
      + (slopeNormal a).im * h₂ - (p 0) * hd

theorem theoremC_test_vector_and_segment_order
    {D : Set (Plane →L[ℝ] ℝ)} {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ}
    (hab : IsGap D a b) (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hna : -a ∈ D) :
    (∃ w : ℤ × ℤ, 0 < b (toPlane w) - a (toPlane w)) ∧
      ∀ t : ℝ, 0 < t → t < 1 → IsSupporting μ (a + t • (b - a)) →
        SlopeCCW a (a + t • (b - a)) b := by
  obtain ⟨-, -, hne, hgap⟩ := hab
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hne
    have h10 := hcon (1, 0)
    have h01 := hcon (0, 1)
    have hneg : toPlane ((-1 : ℤ), (0 : ℤ)) = -toPlane (1, 0) := by
      ext i; fin_cases i <;> simp [toPlane]
    have hneg' : toPlane ((0 : ℤ), (-1 : ℤ)) = -toPlane (0, 1) := by
      ext i; fin_cases i <;> simp [toPlane]
    have h10' := hcon (-1, 0)
    have h01' := hcon (0, -1)
    rw [hneg] at h10'
    rw [hneg'] at h01'
    simp only [map_neg] at h10' h01'
    apply slopeNormal_injective
    apply Complex.ext
    · simp only [slopeNormal]; linarith
    · simp only [slopeNormal]; linarith
  · intro t ht0 ht1 hr
    set r := a + t • (b - a) with hrdef
    have hrsup : IsSupporting μ r := hr
    obtain ⟨p, hpμ, hpr, -⟩ := hr
    have hap : a p ≤ 1 := ha.choose_spec.2.2 p hpμ.le
    have hbp : b p ≤ 1 := hb.choose_spec.2.2 p hpμ.le
    have hrp : r p = (1 - t) * a p + t * b p := by
      simp only [hrdef, add_apply, smul_apply, sub_apply, smul_eq_mul]; ring
    have hap1 : a p = 1 := by nlinarith
    have hbp1 : b p = 1 := by nlinarith
    have hna0 := slopeNormal_ne_zero_of_supporting ha
    rcases lt_trichotomy 0 (complexDet (slopeNormal a) (slopeNormal b)) with hd | hd | hd
    · have h1 : 0 < complexDet (slopeNormal a) (slopeNormal r) := by
        rw [hrdef, complexDet_slopeNormal_apply]; exact mul_pos ht0 hd
      have h2 : 0 < complexDet (slopeNormal r) (slopeNormal b) := by
        rw [hrdef, complexDet_slopeNormal_apply']; exact mul_pos (by linarith) hd
      have hself (u : Plane →L[ℝ] ℝ) : complexDet (slopeNormal u) (slopeNormal u) = 0 := by
        simp [complexDet]; ring
      have har : a ≠ r := by rintro he; rw [← he, hself] at h1; exact lt_irrefl _ h1
      have hrb : r ≠ b := by rintro he; rw [he, hself] at h2; exact lt_irrefl _ h2
      exact slopeCCW_of_two_nonneg_normal_dets ha hrsup hb har hrb hne h1.le h2.le
    · exact absurd (eq_of_det_eq_zero_common_value hap1 hbp1 hd.symm) hne
    · exfalso
      apply hgap (-a) hna
      have hnb0 := slopeNormal_ne_zero_of_supporting hb
      have h1 : 0 < complexDet (-slopeNormal a) (slopeNormal b) := by
        simp only [complexDet, Complex.neg_re, Complex.neg_im] at hd ⊢; linarith
      have h2 : 0 < complexDet (slopeNormal b) (slopeNormal a) := by
        rw [complexDet_swap]; linarith
      have ho := argCCW_of_pos_dets (neg_ne_zero.mpr hna0) hnb0 hna0 h1 h2 (by
        intro c hc he
        apply hna0
        have : (1 + (c : ℂ)) * slopeNormal a = 0 := by linear_combination he
        rcases mul_eq_zero.mp this with h | h
        · exfalso
          have := congrArg Complex.re h
          simp at this; linarith
        · exact h)
      show ArgCCW (slopeNormal a) (slopeNormal (-a)) (slopeNormal b)
      rw [slopeNormal_neg]
      exact ho.rotate.rotate

end AhlbergHoffman.A2.PartA
