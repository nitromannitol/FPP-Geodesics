/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.PartA.TheoremC.GeometryAux

/-!
# Helpers for `slopeCCW_of_det_nonneg`: extreme points of the dual ball

Elementary facts about the extreme points of the dual ball `{ρ | ρ ≤ μ}`: the ball is convex and
symmetric, extreme points are nonzero (the ball has two further points `±ρ`), no extreme point is a
positive multiple of another one (the segment to `0`), and three distinct extreme points are never
collinear. The key sign step: if `b` is a nonzero extreme point and `a, c` lie in the ball, the
determinants `det(a, b)` and `det(b, c)` cannot both be nonpositive while the sum
`det(a, b) + det(b, c) + det(c, a)` is positive (then `b` is a convex combination of `a, c, 0`).
-/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- The dual ball is convex. -/
theorem orientDet_convex_dualBall (μ : PlaneNorm) : Convex ℝ (dualBall μ) := by
  intro ρ hρ σ hσ s t hs ht hst x
  have h1 : ρ x ≤ μ.1 x := hρ x
  have h2 : σ x ≤ μ.1 x := hσ x
  calc (s • ρ + t • σ) x = s * ρ x + t * σ x := by simp
    _ ≤ s * μ.1 x + t * μ.1 x :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)
    _ = μ.1 x := by rw [← add_mul, hst, one_mul]

/-- `0` lies in the dual ball. -/
theorem orientDet_zero_mem (μ : PlaneNorm) : (0 : Plane →L[ℝ] ℝ) ∈ dualBall μ := by
  intro x
  simp only [zero_apply]
  exact apply_nonneg _ _

/-- The dual ball is symmetric. -/
theorem orientDet_neg_mem (μ : PlaneNorm) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ dualBall μ) :
    -ρ ∈ dualBall μ := by
  intro x
  have h : ρ (-x) ≤ μ.1 (-x) := hρ (-x)
  rw [map_neg, map_neg_eq_map] at h
  simpa only [neg_apply] using h

/-- Extremality of a point of the dual ball, in the two-sided form. -/
theorem orientDet_extreme_seg (μ : PlaneNorm) {x y z : Plane →L[ℝ] ℝ} (hx : x ∈ extremeSlopes μ)
    (hy : y ∈ dualBall μ) (hz : z ∈ dualBall μ) (hseg : x ∈ openSegment ℝ y z) :
    y = x ∧ z = x :=
  (mem_extremePoints.mp hx).2 y hy z hz hseg

/-- An extreme point of the dual ball is nonzero, as soon as the ball has a second point. -/
theorem orientDet_ne_zero (μ : PlaneNorm) {x y : Plane →L[ℝ] ℝ} (hx : x ∈ extremeSlopes μ)
    (hy : y ∈ dualBall μ) (hxy : y ≠ x) : x ≠ 0 := by
  intro h0
  have hseg : (0 : Plane →L[ℝ] ℝ) ∈ openSegment ℝ y (-y) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have := orientDet_extreme_seg μ hx hy (orientDet_neg_mem μ hy) (by rw [h0]; exact hseg)
  exact hxy this.1

/-- No extreme point of the dual ball is a positive multiple of a different one. -/
theorem orientDet_ne_pos_smul (μ : PlaneNorm) {x y : Plane →L[ℝ] ℝ} (hx : x ∈ extremeSlopes μ)
    (hy : y ∈ extremeSlopes μ) (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) : y ≠ t • x := by
  intro h
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  · have hseg : y ∈ openSegment ℝ x 0 :=
      ⟨t, 1 - t, ht, by linarith, by ring, by rw [h]; simp⟩
    exact hxy (orientDet_extreme_seg μ hy hx.1 (orientDet_zero_mem μ) hseg).1
  · rw [heq, one_smul] at h
    exact hxy h.symm
  · have hseg : x ∈ openSegment ℝ y 0 :=
      ⟨t⁻¹, 1 - t⁻¹, inv_pos.mpr ht, by
        have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        linarith, by ring, by rw [h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; simp⟩
    exact hxy (orientDet_extreme_seg μ hx hy.1 (orientDet_zero_mem μ) hseg).1.symm

/-- Three distinct extreme points of the dual ball are never affinely dependent in the form
`c - a = t (b - a)`. -/
theorem orientDet_not_collinear (μ : PlaneNorm) {a b c : Plane →L[ℝ] ℝ}
    (ha : a ∈ extremeSlopes μ) (hb : b ∈ extremeSlopes μ) (hc : c ∈ extremeSlopes μ)
    (hbc : b ≠ c) (hac : a ≠ c) {t : ℝ} (h : c - a = t • (b - a)) : False := by
  have hc' : c = (1 - t) • a + t • b := by
    have : c = a + t • (b - a) := by rw [← h]; abel
    rw [this]; module
  rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
  · -- `a` lies in the open segment from `c` to `b`
    have h1t : 0 < 1 - t := by linarith
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w * (1 - t) = 1 := ⟨(1 - t)⁻¹, inv_mul_cancel₀ h1t.ne'⟩
    have hwpos : 0 < w := by
      by_contra hneg
      nlinarith [not_lt.mp hneg]
    have hseg : a ∈ openSegment ℝ c b :=
      ⟨w, -t * w, hwpos, by nlinarith, by linarith, by
        calc w • c + (-t * w) • b = (w * (1 - t)) • a + (w * t + -t * w) • b := by
              rw [hc']; module
          _ = a := by
              have h0 : w * t + -t * w = 0 := by ring
              rw [hw, h0]; simp⟩
    exact hac (orientDet_extreme_seg μ ha hc.1 hb.1 hseg).1.symm
  · rw [ht0, zero_smul, sub_eq_zero] at h
    exact hac h.symm
  · rcases lt_trichotomy t 1 with ht1 | ht1 | ht1
    · have hseg : c ∈ openSegment ℝ a b :=
        ⟨1 - t, t, by linarith, ht0, by ring, hc'.symm⟩
      exact hac (orientDet_extreme_seg μ hc ha.1 hb.1 hseg).1
    · rw [ht1, one_smul] at h
      exact hbc (sub_left_inj.mp h).symm
    · have ht : 0 < t := by linarith
      have hseg : b ∈ openSegment ℝ c a :=
        ⟨t⁻¹, 1 - t⁻¹, inv_pos.mpr ht, by
          have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
          linarith, by ring, by
          calc t⁻¹ • c + (1 - t⁻¹) • a = (t⁻¹ * t) • b + (t⁻¹ * (1 - t) + (1 - t⁻¹)) • a := by
                rw [hc']; module
            _ = b := by
                have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
                have h2 : t⁻¹ * (1 - t) + (1 - t⁻¹) = 1 - t⁻¹ * t := by ring
                rw [h2, h1]; simp⟩
      exact hbc (orientDet_extreme_seg μ hb hc.1 ha.1 hseg).1.symm

/-- The `ℂ`-determinant of the normals in terms of the values on the basis. -/
theorem orientDet_complexDet_eq (a b : Plane →L[ℝ] ℝ) :
    complexDet (slopeNormal a) (slopeNormal b) =
      a (toPlane (1, 0)) * b (toPlane (0, 1)) - a (toPlane (0, 1)) * b (toPlane (1, 0)) := rfl

/-- Cramer's identity for three functionals on the plane. -/
theorem orientDet_cramer (a b c : Plane →L[ℝ] ℝ) :
    complexDet (slopeNormal b) (slopeNormal c) • a + complexDet (slopeNormal c) (slopeNormal a) • b +
      complexDet (slopeNormal a) (slopeNormal b) • c = 0 := by
  apply slopeNormal_injective
  apply Complex.ext <;> simp [slopeNormal, complexDet] <;> ring

/-- The normal of a nonzero functional is nonzero. -/
theorem orientDet_slopeNormal_ne_zero {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) : slopeNormal r ≠ 0 := by
  intro h
  exact hr (slopeNormal_injective (h.trans (by apply Complex.ext <;> simp [slopeNormal])))

/-- The normals of distinct extreme points are not positively proportional. -/
theorem orientDet_normal_ne_pos_mul (μ : PlaneNorm) {x y : Plane →L[ℝ] ℝ}
    (hx : x ∈ extremeSlopes μ) (hy : y ∈ extremeSlopes μ) (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) :
    slopeNormal y ≠ (t : ℂ) * slopeNormal x := by
  intro h
  refine orientDet_ne_pos_smul μ hx hy hxy ht (slopeNormal_injective ?_)
  rw [slopeNormal_smul]
  exact h

/-- **Sign step.** If `b` is a nonzero extreme point of the dual ball and `a, c` lie in the ball, the
determinants `det(a, b)` and `det(b, c)` of the normals cannot both be nonpositive while
`det(a, b) + det(b, c) + det(c, a)` is positive: then `b` would be a convex combination of `a`, `c`
and `0`. -/
theorem orientDet_not_two_nonpos (μ : PlaneNorm) {a b c : Plane →L[ℝ] ℝ} (ha : a ∈ dualBall μ)
    (hb : b ∈ extremeSlopes μ) (hc : c ∈ dualBall μ) (hb0 : b ≠ 0)
    (hp : complexDet (slopeNormal a) (slopeNormal b) ≤ 0)
    (hq : complexDet (slopeNormal b) (slopeNormal c) ≤ 0)
    (hD : 0 < complexDet (slopeNormal a) (slopeNormal b) + complexDet (slopeNormal b) (slopeNormal c) +
      complexDet (slopeNormal c) (slopeNormal a)) : False := by
  set p := complexDet (slopeNormal a) (slopeNormal b) with hpdef
  set q := complexDet (slopeNormal b) (slopeNormal c) with hqdef
  set s := complexDet (slopeNormal c) (slopeNormal a) with hsdef
  have hs : 0 < s := by linarith
  have hcr : q • a + s • b + p • c = 0 := orientDet_cramer a b c
  have h1 : s • b = (-q) • a + (-p) • c :=
    calc s • b = (q • a + s • b + p • c) - q • a - p • c := by abel
      _ = (-q) • a + (-p) • c := by rw [hcr]; module
  have hb' : b = (-q / s) • a + (-p / s) • c := by
    calc b = s⁻¹ • (s • b) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = s⁻¹ • ((-q) • a + (-p) • c) := by rw [h1]
      _ = (-q / s) • a + (-p / s) • c := by module
  have hα : 0 ≤ -q / s := div_nonneg (neg_nonneg.mpr hq) hs.le
  have hγ : 0 ≤ -p / s := div_nonneg (neg_nonneg.mpr hp) hs.le
  have hm1 : 1 - (-q / s + -p / s) = (p + q + s) / s := by field_simp; ring
  have h1m : 0 < 1 - (-q / s + -p / s) := by rw [hm1]; exact div_pos hD hs
  by_cases hm : -q / s + -p / s = 0
  · have hα0 : -q / s = 0 := by linarith
    have hγ0 : -p / s = 0 := by linarith
    apply hb0
    rw [hb', hα0, hγ0]
    simp
  · have hmpos : 0 < -q / s + -p / s := lt_of_le_of_ne (by linarith) (Ne.symm hm)
    have hy : ((-q / s) / (-q / s + -p / s)) • a + ((-p / s) / (-q / s + -p / s)) • c ∈ dualBall μ :=
      orientDet_convex_dualBall μ ha hc (div_nonneg hα hmpos.le) (div_nonneg hγ hmpos.le)
        (by rw [← add_div, div_self hm])
    have hseg : b ∈ openSegment ℝ (((-q / s) / (-q / s + -p / s)) • a +
        ((-p / s) / (-q / s + -p / s)) • c) 0 :=
      ⟨-q / s + -p / s, 1 - (-q / s + -p / s), hmpos, h1m, by ring, by
        rw [hb']
        simp only [smul_add, smul_smul, smul_zero, add_zero]
        rw [mul_div_cancel₀ _ hm, mul_div_cancel₀ _ hm]⟩
    exact hb0 (orientDet_extreme_seg μ hb hy (orientDet_zero_mem μ) hseg).2.symm

/-- A vanishing determinant of `(b - a, c - a)` in the normal coordinates makes `c - a` a multiple of
`b - a`, when `a ≠ b`. -/
theorem orientDet_exists_collinear {a b c : Plane →L[ℝ] ℝ} (hab : a ≠ b)
    (h0 : (b (toPlane (1, 0)) - a (toPlane (1, 0))) * (c (toPlane (0, 1)) - a (toPlane (0, 1))) -
      (b (toPlane (0, 1)) - a (toPlane (0, 1))) * (c (toPlane (1, 0)) - a (toPlane (1, 0))) = 0) :
    ∃ t : ℝ, c - a = t • (b - a) := by
  set u1 := b (toPlane (1, 0)) - a (toPlane (1, 0)) with hu1
  set u2 := b (toPlane (0, 1)) - a (toPlane (0, 1)) with hu2
  set v1 := c (toPlane (1, 0)) - a (toPlane (1, 0)) with hv1
  set v2 := c (toPlane (0, 1)) - a (toPlane (0, 1)) with hv2
  have hn : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra hneg
    have e1 : u1 = 0 := by nlinarith [not_lt.mp hneg, sq_nonneg u1, sq_nonneg u2]
    have e2 : u2 = 0 := by nlinarith [not_lt.mp hneg, sq_nonneg u1, sq_nonneg u2]
    apply hab
    apply slopeNormal_injective
    apply Complex.ext
    · show a (toPlane (1, 0)) = b (toPlane (1, 0))
      linarith
    · show a (toPlane (0, 1)) = b (toPlane (0, 1))
      linarith
  refine ⟨(u1 * v1 + u2 * v2) / (u1 ^ 2 + u2 ^ 2), slopeNormal_injective ?_⟩
  apply Complex.ext
  · simp only [slopeNormal]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    change v1 = _ * u1
    rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
    linear_combination (-u2) * h0
  · simp only [slopeNormal]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    change v2 = _ * u2
    rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
    linear_combination u1 * h0

end AhlbergHoffman.A2.Prescribed
