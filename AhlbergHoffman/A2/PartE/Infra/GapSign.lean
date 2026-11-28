/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerAux
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# The sign of the slope arc of a corner gap

For the gap `J = (a, b)` with corner `p_J`, the contour argument uses `-Rot(b - a) = |b - a| u_J`.
This file proves the convex-geometry lemma behind it.

* `gap_sign`: if `a ≠ b` are supporting functionals of the unit ball of `μ`, `μ p = 1`, and every
  supporting `r` strictly counterclockwise between `a` and `b` satisfies `r p = 1`, then
  `(b - a)(planeRot p) > 0`.

Proof. Write `n_r = (r e₁, r e₂)` as a complex number and `z = p₀ + i p₁`; then `conj z * n_r` has real
part `r p` and imaginary part `r (planeRot p)`. The endpoints satisfy `a p = b p = 1`
(`PartB.endpoints_eq_one_of_arc_eval`), so `conj z * n_a` and `conj z * n_b` lie on the line `Re = 1`.
If `(b - a)(planeRot p) < 0` the counterclockwise arc from `a` to `b` is the long one: the supporting
functional `r_*` with normal `-z` lies on it (principal arguments increase cyclically, handled by
`gapSign_cyclic`), and `r_* p < 0 ≠ 1` contradicts the hypothesis. The case `(b - a)(planeRot p) = 0`
forces `a = b`.
-/

@[expose] public section

open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

/-! ### Coordinates -/

private lemma gapSign_toPlane_e0 : toPlane (1, 0) = Convex.e0 := by
  ext i
  fin_cases i <;> simp [toPlane, Convex.e0]

private lemma gapSign_toPlane_e1 : toPlane (0, 1) = Convex.e1 := by
  ext i
  fin_cases i <;> simp [toPlane, Convex.e1]

/-- The normal `n_r = (r e₁, r e₂)` of a functional, as a complex number. -/
private noncomputable def gapSignNormal (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

/-- A point of the plane as a complex number. -/
private noncomputable def gapSignPoint (p : Plane) : ℂ := ⟨p 0, p 1⟩

private lemma gapSign_apply (r : Plane →L[ℝ] ℝ) (q : Plane) :
    r q = q 0 * r (toPlane (1, 0)) + q 1 * r (toPlane (0, 1)) := by
  conv_lhs => rw [Convex.decomp q]
  rw [map_add, map_smul, map_smul, gapSign_toPlane_e0, gapSign_toPlane_e1, smul_eq_mul,
    smul_eq_mul]

private lemma gapSign_re (r : Plane →L[ℝ] ℝ) (p : Plane) :
    ((starRingEnd ℂ) (gapSignPoint p) * gapSignNormal r).re = r p := by
  rw [gapSign_apply r p]
  simp [gapSignPoint, gapSignNormal, Complex.mul_re]

private lemma gapSign_im (r : Plane →L[ℝ] ℝ) (p : Plane) :
    ((starRingEnd ℂ) (gapSignPoint p) * gapSignNormal r).im = r (planeRot p) := by
  rw [gapSign_apply r (planeRot p)]
  simp [planeRot, gapSignPoint, gapSignNormal, Complex.mul_im]
  ring

private lemma gapSign_normal_injective {a b : Plane →L[ℝ] ℝ}
    (h : gapSignNormal a = gapSignNormal b) : a = b := by
  have h0 : a (toPlane (1, 0)) = b (toPlane (1, 0)) := congrArg Complex.re h
  have h1 : a (toPlane (0, 1)) = b (toPlane (0, 1)) := congrArg Complex.im h
  ext q
  rw [gapSign_apply a q, gapSign_apply b q, h0, h1]

/-! ### Cyclic order of reduced angles -/

private lemma gapSign_kdiff {φ₁ φ₂ t₁ t₂ : ℝ} {k₁ k₂ : ℤ} (hφ : φ₁ < φ₂)
    (hφ' : φ₂ < φ₁ + 2 * Real.pi) (ht₁ : t₁ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ht₂ : t₂ ∈ Set.Ioc (-Real.pi) Real.pi) (e₁ : t₁ - φ₁ = 2 * Real.pi * k₁)
    (e₂ : t₂ - φ₂ = 2 * Real.pi * k₂) : k₂ = k₁ ∨ k₂ = k₁ - 1 := by
  have hpi := Real.pi_pos
  have hlt : ((k₂ : ℝ) - k₁) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hgt : (-2 : ℝ) * (2 * Real.pi) < ((k₂ : ℝ) - k₁) * (2 * Real.pi) := by
    nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have h1 : (k₂ : ℝ) - k₁ < 1 := lt_of_mul_lt_mul_right hlt (by positivity)
  have h2 : (-2 : ℝ) < (k₂ : ℝ) - k₁ := lt_of_mul_lt_mul_right hgt (by positivity)
  have h1' : k₂ - k₁ < 1 := by exact_mod_cast h1
  have h2' : -2 < k₂ - k₁ := by exact_mod_cast h2
  omega

/-- If `φ₁ < φ₂ < φ₃ < φ₁ + 2π` and `tᵢ ∈ (-π, π]` are congruent to `φᵢ` modulo `2π`, then
`t₁, t₂, t₃` are in strict cyclic order. -/
private lemma gapSign_cyclic {φ₁ φ₂ φ₃ t₁ t₂ t₃ : ℝ} {k₁ k₂ k₃ : ℤ} (h12 : φ₁ < φ₂)
    (h23 : φ₂ < φ₃) (h3 : φ₃ < φ₁ + 2 * Real.pi) (ht₁ : t₁ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ht₂ : t₂ ∈ Set.Ioc (-Real.pi) Real.pi) (ht₃ : t₃ ∈ Set.Ioc (-Real.pi) Real.pi)
    (e₁ : t₁ - φ₁ = 2 * Real.pi * k₁) (e₂ : t₂ - φ₂ = 2 * Real.pi * k₂)
    (e₃ : t₃ - φ₃ = 2 * Real.pi * k₃) :
    (t₁ < t₂ ∧ t₂ < t₃) ∨ (t₂ < t₃ ∧ t₃ < t₁) ∨ (t₃ < t₁ ∧ t₁ < t₂) := by
  have hpi := Real.pi_pos
  have d12 := gapSign_kdiff h12 (by linarith) ht₁ ht₂ e₁ e₂
  have d23 := gapSign_kdiff h23 (by linarith) ht₂ ht₃ e₂ e₃
  have d13 := gapSign_kdiff (h12.trans h23) h3 ht₁ ht₃ e₁ e₃
  rcases d12 with h | h <;> rcases d23 with h' | h'
  · -- `k₁ = k₂ = k₃`
    have a2 : (k₂ : ℝ) = k₁ := by exact_mod_cast h
    have a3 : (k₃ : ℝ) = k₂ := by exact_mod_cast h'
    left
    constructor <;> nlinarith
  · -- `k₂ = k₁`, `k₃ = k₂ - 1`
    have a2 : (k₂ : ℝ) = k₁ := by exact_mod_cast h
    have a3 : (k₃ : ℝ) = k₂ - 1 := by exact_mod_cast h'
    right; right
    constructor <;> nlinarith
  · -- `k₂ = k₁ - 1`, `k₃ = k₂`
    have a2 : (k₂ : ℝ) = k₁ - 1 := by exact_mod_cast h
    have a3 : (k₃ : ℝ) = k₂ := by exact_mod_cast h'
    right; left
    constructor <;> nlinarith
  · omega

/-! ### The opposite direction lies on the long arc -/

private lemma gapSign_arg_angle {z n : ℂ} (hz : z ≠ 0) (hw : starRingEnd ℂ z * n ≠ 0) :
    (Complex.arg n : Real.Angle) = Complex.arg z + Complex.arg (starRingEnd ℂ z * n) := by
  have h : ((Complex.normSq z : ℝ) : ℂ) * n = z * (starRingEnd ℂ z * n) := by
    rw [← mul_assoc, Complex.mul_conj]
  have hpos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have h' : (Complex.arg (((Complex.normSq z : ℝ) : ℂ) * n) : Real.Angle) =
      (Complex.arg (z * (starRingEnd ℂ z * n)) : Real.Angle) := by rw [h]
  rw [Complex.arg_real_mul n hpos, Complex.arg_mul_coe_angle hz hw] at h'
  exact h'

private lemma gapSign_arg_opp {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    (Complex.arg (-((c : ℂ) * z)) : Real.Angle) = Complex.arg z + Real.pi := by
  have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hz
  rw [Complex.arg_neg_coe_angle hcz, Complex.arg_real_mul z hc]

private lemma gapSign_argCCW {z na nb : ℂ} {c : ℝ} (hz : z ≠ 0) (hc : 0 < c)
    (ha : (starRingEnd ℂ z * na).re = 1) (hb : (starRingEnd ℂ z * nb).re = 1)
    (him : (starRingEnd ℂ z * nb).im < (starRingEnd ℂ z * na).im) :
    ArgCCW na (-((c : ℂ) * z)) nb := by
  have hwa0 : starRingEnd ℂ z * na ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hwb0 : starRingEnd ℂ z * nb ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hna : na ≠ 0 := fun h => hwa0 (by rw [h, mul_zero])
  have hnb : nb ≠ 0 := fun h => hwb0 (by rw [h, mul_zero])
  have hns : -((c : ℂ) * z) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hz)
  refine ⟨hna, hns, hnb, ?_⟩
  have hα : |Complex.arg (starRingEnd ℂ z * na)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [ha]; exact one_pos))
  have hβ : |Complex.arg (starRingEnd ℂ z * nb)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hb]; exact one_pos))
  rw [abs_lt] at hα hβ
  have hαβ : Complex.arg (starRingEnd ℂ z * nb) < Complex.arg (starRingEnd ℂ z * na) := by
    have ta : Real.tan (Complex.arg (starRingEnd ℂ z * na)) = (starRingEnd ℂ z * na).im := by
      rw [Complex.tan_arg, ha, div_one]
    have tb : Real.tan (Complex.arg (starRingEnd ℂ z * nb)) = (starRingEnd ℂ z * nb).im := by
      rw [Complex.tan_arg, hb, div_one]
    by_contra hnot
    push Not at hnot
    have := Real.strictMonoOn_tan.monotoneOn ⟨hα.1, hα.2⟩ ⟨hβ.1, hβ.2⟩ hnot
    linarith
  have hpi := Real.pi_pos
  obtain ⟨ka, hka⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((Complex.arg na : ℝ) : Real.Angle) =
      ((Complex.arg z + Complex.arg (starRingEnd ℂ z * na) : ℝ) : Real.Angle) by
        rw [Real.Angle.coe_add]; exact gapSign_arg_angle hz hwa0)
  obtain ⟨kb, hkb⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((Complex.arg nb : ℝ) : Real.Angle) =
      ((Complex.arg z + Complex.arg (starRingEnd ℂ z * nb) : ℝ) : Real.Angle) by
        rw [Real.Angle.coe_add]; exact gapSign_arg_angle hz hwb0)
  obtain ⟨ks, hks⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((Complex.arg (-((c : ℂ) * z)) : ℝ) : Real.Angle) =
      ((Complex.arg z + Real.pi : ℝ) : Real.Angle) by
        rw [Real.Angle.coe_add]; exact gapSign_arg_opp hz hc)
  have hcyc := gapSign_cyclic
    (φ₁ := Complex.arg z + Complex.arg (starRingEnd ℂ z * nb))
    (φ₂ := Complex.arg z + Complex.arg (starRingEnd ℂ z * na))
    (φ₃ := Complex.arg z + Real.pi)
    (by linarith) (by linarith) (by linarith)
    ⟨Complex.neg_pi_lt_arg nb, Complex.arg_le_pi nb⟩
    ⟨Complex.neg_pi_lt_arg na, Complex.arg_le_pi na⟩
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ hkb hka hks
  rcases hcyc with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-! ### The supporting functional opposite to `p` -/

private lemma gapSign_grad_coord (r : Plane →L[ℝ] ℝ) :
    (Convex.grad r) 0 = r (toPlane (1, 0)) ∧ (Convex.grad r) 1 = r (toPlane (0, 1)) := by
  constructor
  · rw [← Convex.inner_grad, gapSign_toPlane_e0, Convex.inner_eq]
    simp [Convex.e0]
  · rw [← Convex.inner_grad, gapSign_toPlane_e1, Convex.inner_eq]
    simp [Convex.e1]

/-- For `p ≠ 0` there is a supporting functional whose normal is a negative multiple of `p`. -/
private lemma gapSign_exists_opposite (μ : PlaneNorm) {p : Plane} (hp : p ≠ 0) :
    ∃ r : Plane →L[ℝ] ℝ, IsSupporting μ r ∧ ∃ c : ℝ, 0 < c ∧
      gapSignNormal r = -((c : ℂ) * gapSignPoint p) := by
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hu : ‖‖p‖⁻¹ • (-p)‖ = 1 := by
    rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne']
  let H := Convex.supportingHomeomorph μ.2
  let sp : Metric.sphere (0 : Plane) 1 := ⟨‖p‖⁻¹ • (-p), by simpa [Metric.mem_sphere] using hu⟩
  let R := H.symm sp
  let r : Plane →L[ℝ] ℝ := R.1
  have hr : IsSupporting μ r := R.2
  have hdir : ‖Convex.grad r‖⁻¹ • Convex.grad r = ‖p‖⁻¹ • (-p) := by
    have h1 : (H R : Plane) = ‖Convex.grad r‖⁻¹ • Convex.grad r :=
      Convex.supportingHomeomorph_apply μ.2 R
    have h2 : (H R : Plane) = ‖p‖⁻¹ • (-p) := congrArg Subtype.val (H.apply_symm_apply sp)
    exact h1.symm.trans h2
  have hgpos : 0 < ‖Convex.grad r‖ :=
    norm_pos_iff.2 (Convex.grad_ne_zero (Convex.IsSupporting.ne_zero hr))
  have hg : Convex.grad r = (‖Convex.grad r‖ * ‖p‖⁻¹) • (-p) := by
    have h2 : Convex.grad r = ‖Convex.grad r‖ • (‖p‖⁻¹ • -p) := by
      rw [← hdir, smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
    rw [smul_smul] at h2
    exact h2
  obtain ⟨hg0, hg1⟩ := gapSign_grad_coord r
  refine ⟨r, hr, ‖Convex.grad r‖ * ‖p‖⁻¹, mul_pos hgpos (inv_pos.2 hpn), ?_⟩
  apply Complex.ext
  · have := congrArg (fun v : Plane => v 0) hg
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at this
    simp [gapSignNormal, gapSignPoint, ← hg0, this]
  · have := congrArg (fun v : Plane => v 1) hg
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at this
    simp [gapSignNormal, gapSignPoint, ← hg1, this]

/-! ### The sign of the slope arc -/

/-- **The sign of the slope arc of a corner gap.** If every supporting functional strictly
counterclockwise between the supporting functionals `a ≠ b` takes the value `1` at the boundary
point `p` of the unit ball, then `(b - a)(planeRot p) > 0`, i.e. `n_b - n_a` is a positive multiple of
`planeRot p`. -/
theorem gap_sign (μ : PlaneNorm) {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a)
    (hb : IsSupporting μ b) (hne : a ≠ b) {p : Plane} (hpμ : μ.1 p = 1)
    (hinter : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) :
    0 < (b - a) (planeRot p) := by
  obtain ⟨hap, hbp⟩ := AhlbergHoffman.A2.PartB.endpoints_eq_one_of_arc_eval μ ha hb hne p hinter
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hpμ
  have hz : gapSignPoint p ≠ 0 := by
    intro h
    apply hp0
    have h0 : p 0 = 0 := congrArg Complex.re h
    have h1 : p 1 = 0 := congrArg Complex.im h
    rw [Convex.eq_iff]
    exact ⟨by simpa using h0, by simpa using h1⟩
  rw [sub_apply]
  rcases lt_trichotomy (b (planeRot p)) (a (planeRot p)) with hlt | heq | hgt
  · exfalso
    obtain ⟨r, hr, c, hc, hn⟩ := gapSign_exists_opposite μ hp0
    have hccw : SlopeCCW a r b := by
      show ArgCCW (gapSignNormal a) (gapSignNormal r) (gapSignNormal b)
      rw [hn]
      exact gapSign_argCCW hz hc (by rw [gapSign_re]; exact hap) (by rw [gapSign_re]; exact hbp)
        (by rw [gapSign_im, gapSign_im]; exact hlt)
    have h1 := hinter r hr hccw
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have hsq : 0 < p 0 ^ 2 + p 1 ^ 2 := by
      rw [← Convex.norm_sq_eq]
      positivity
    have h0 : r (toPlane (1, 0)) = -(c * p 0) := by
      have := congrArg Complex.re hn
      simpa [gapSignNormal, gapSignPoint] using this
    have h1' : r (toPlane (0, 1)) = -(c * p 1) := by
      have := congrArg Complex.im hn
      simpa [gapSignNormal, gapSignPoint] using this
    have hrp : r p < 0 := by
      rw [gapSign_apply r p, h0, h1']
      nlinarith
    linarith
  · exfalso
    apply hne
    apply gapSign_normal_injective
    have hzc : starRingEnd ℂ (gapSignPoint p) ≠ 0 := (map_ne_zero _).2 hz
    refine mul_left_cancel₀ hzc (Complex.ext ?_ ?_)
    · rw [gapSign_re, gapSign_re, hap, hbp]
    · rw [gapSign_im, gapSign_im, heq]
  · linarith

end AhlbergHoffman.A2.PartE
