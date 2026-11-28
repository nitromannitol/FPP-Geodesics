/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Line
/-!
# Lattice staircases in an arbitrary direction

The Bresenham staircase `bres` is a simple lattice ray that stays within bounded distance of a
Euclidean ray in any prescribed direction. In a rotated frame the staircase from `z` is
`ξ(z) + k c + e` with `|e| ≤ 2`, so a cone around the direction is preserved far from the origin.
-/
@[expose] public section
open Complex Real AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late


/-- The Bresenham staircase from `z` with signs `σ, τ` and slope parameter `t`. -/
noncomputable def bres (σ τ : ℤ) (t : ℝ) (z : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  (z.1 + σ * ⌊(k : ℝ) * t⌋, z.2 + τ * ((k : ℤ) - ⌊(k : ℝ) * t⌋))

theorem floor_step {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    ⌊(k : ℝ) * t⌋ ≤ ⌊((k + 1 : ℕ) : ℝ) * t⌋ ∧ ⌊((k + 1 : ℕ) : ℝ) * t⌋ ≤ ⌊(k : ℝ) * t⌋ + 1 := by
  refine ⟨Int.floor_mono ?_, ?_⟩
  · push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · rw [← Int.floor_add_one]
    apply Int.floor_mono
    push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem bres_adj {σ τ : ℤ} {t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (z : ℤ × ℤ) (k : ℕ) :
    squareLattice.Adj (bres σ τ t z k) (bres σ τ t z (k + 1)) := by
  obtain ⟨a, b⟩ := floor_step h0 h1 k
  rw [squareLattice_adj_iff]
  unfold bres
  push_cast at a b ⊢
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp <;> omega

theorem bres_inj {σ τ : ℤ} {t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (z : ℤ × ℤ) :
    Function.Injective (bres σ τ t z) := by
  have key : ∀ k, σ * ((bres σ τ t z k).1 - z.1) + τ * ((bres σ τ t z k).2 - z.2) = k := by
    intro k
    unfold bres
    simp only
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring
  intro a b h
  have := key a
  rw [h, key b] at this
  exact_mod_cast this.symm

theorem isRay_bres {σ τ : ℤ} {t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (z : ℤ × ℤ) : Planar.IsRay squareLattice (bres σ τ t z) :=
  ⟨bres_adj hσ hτ h0 h1 z, bres_inj hσ hτ z⟩

/-- The unit complex number of rotation by `-θ`. -/
noncomputable def rotm (θ : ℝ) : ℂ := ⟨Real.cos θ, -Real.sin θ⟩

theorem norm_rotm (θ : ℝ) : ‖rotm θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [rotm]
  rw [show Real.cos θ * Real.cos θ + -Real.sin θ * -Real.sin θ = 1 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  simp

theorem xi_polar (ζ : ℂ) (θ : ℝ) :
    (ζ * rotm θ).re = ‖ζ‖ * Real.cos (ζ.arg - θ) ∧
      (ζ * rotm θ).im = ‖ζ‖ * Real.sin (ζ.arg - θ) := by
  have h1 := Complex.norm_mul_cos_arg ζ
  have h2 := Complex.norm_mul_sin_arg ζ
  simp only [Complex.mul_re, Complex.mul_im, rotm]
  rw [Real.cos_sub, Real.sin_sub, ← h1, ← h2]
  constructor <;> ring

theorem exists_bres_xi {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ (σ τ : ℤ) (t c : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 < c ∧
      ∀ (z : ℤ × ℤ) (k : ℕ), ∃ e : ℂ, ‖e‖ ≤ 2 ∧
        μ * cc (bres σ τ t z k) = μ * cc z + (((k : ℝ) * c : ℝ) : ℂ) + e := by
  set x : ℝ := μ.re with hx
  set y : ℝ := -μ.im with hy
  have hs : 0 < |x| + |y| := by
    by_contra h
    have h1 : |x| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
    have h2 : |y| = 0 := by linarith [abs_nonneg x, abs_nonneg y]
    have hx0 : μ.re = 0 := abs_eq_zero.mp h1
    have hy0 : μ.im = 0 := by have := abs_eq_zero.mp h2; simpa [hy] using this
    have : μ = 0 := Complex.ext hx0 hy0
    rw [this] at hμ; simp at hμ
  set s : ℝ := |x| + |y| with hsdef
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) * |x| = x := by
    by_cases h : 0 ≤ x
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg (not_le.mp h)]⟩
  obtain ⟨τ, hτ, hτy⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) * |y| = y := by
    by_cases h : 0 ≤ y
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg (not_le.mp h)]⟩
  refine ⟨σ, τ, |x| / s, 1 / s, hσ, hτ, by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_one hs]; linarith [abs_nonneg y]
  intro z k
  obtain ⟨Fi, hFi⟩ : ∃ Fi : ℤ, Fi = ⌊(k : ℝ) * (|x| / s)⌋ := ⟨_, rfl⟩
  have hF1 : (Fi : ℝ) ≤ (k : ℝ) * (|x| / s) := by rw [hFi]; exact Int.floor_le _
  have hF2 : (k : ℝ) * (|x| / s) < (Fi : ℝ) + 1 := by rw [hFi]; exact Int.lt_floor_add_one _
  have hbr : bres σ τ (|x| / s) z k = (z.1 + σ * Fi, z.2 + τ * ((k : ℤ) - Fi)) := by
    rw [hFi]; rfl
  set ε : ℂ := ⟨(σ : ℝ) * ((Fi : ℝ) - (k : ℝ) * (|x| / s)), (τ : ℝ) * ((k : ℝ) * (|x| / s) - (Fi : ℝ))⟩
    with hε
  have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hτ1 : |(τ : ℝ)| = 1 := by rcases hτ with rfl | rfl <;> simp
  have hs0 : s ≠ 0 := hs.ne'
  have h1x : 1 - |x| / s = |y| / s := by field_simp; linarith
  have heq : cc (bres σ τ (|x| / s) z k) =
      cc z + (((k : ℝ) * (1 / s) : ℝ) : ℂ) * (starRingEnd ℂ μ) + ε := by
    rw [hbr]
    apply Complex.ext
    · simp only [cc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, hε]
      push_cast
      linear_combination ((k : ℝ) / s) * hσx
    · simp only [cc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, hε]
      push_cast
      have : (τ : ℝ) * (k : ℝ) * (1 - |x| / s) = (k : ℝ) / s * y := by
        rw [h1x]; linear_combination ((k : ℝ) / s) * hτy
      linear_combination this
  have hmu : μ * starRingEnd ℂ μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; simp
  refine ⟨μ * ε, ?_, ?_⟩
  · rw [norm_mul, hμ, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im ε).trans ?_
    have a1 : |ε.re| ≤ 1 := by
      simp only [hε]; rw [abs_mul, hσ1, one_mul, abs_le]; constructor <;> linarith
    have a2 : |ε.im| ≤ 1 := by
      simp only [hε]; rw [abs_mul, hτ1, one_mul, abs_le]; constructor <;> linarith
    linarith
  · rw [heq, mul_add, mul_add]
    have : μ * ((((k : ℝ) * (1 / s) : ℝ) : ℂ) * starRingEnd ℂ μ) = (((k : ℝ) * (1 / s) : ℝ) : ℂ) := by
      rw [mul_left_comm, hmu, mul_one]
    rw [this]


/-- One step of the cone argument: a point `ξ₀` in the cone of slope `T₀`, far from the origin, moved
by a nonnegative real plus an error of size at most `2`, lies in the cone of slope `T > T₀`. -/
theorem cone_step {T T₀ : ℝ} (hT : 0 ≤ T) {ξ₀ ξ e : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (he : ‖e‖ ≤ 2) (hξ : ξ = ξ₀ + (s : ℂ) + e) (h0 : |ξ₀.im| ≤ T₀ * ξ₀.re)
    (hfar : 2 * (1 + T) ≤ (T - T₀) * ξ₀.re) :
    |ξ.im| ≤ T * ξ.re ∧ ξ₀.re - 2 ≤ ξ.re := by
  have e1 : |e.re| ≤ 2 := (Complex.abs_re_le_norm e).trans he
  have e2 : |e.im| ≤ 2 := (Complex.abs_im_le_norm e).trans he
  have hre : ξ.re = ξ₀.re + s + e.re := by rw [hξ]; simp
  have him : ξ.im = ξ₀.im + e.im := by rw [hξ]; simp
  have h1 : ξ₀.re - 2 ≤ ξ.re := by
    rw [hre]; linarith [(abs_le.mp e1).1]
  refine ⟨?_, h1⟩
  have h2 : |ξ.im| ≤ T₀ * ξ₀.re + 2 := by
    rw [him]
    calc |ξ₀.im + e.im| ≤ |ξ₀.im| + |e.im| := abs_add_le _ _
      _ ≤ T₀ * ξ₀.re + 2 := by linarith
  nlinarith

theorem rotm_re (ζ : ℂ) (θ : ℝ) : (ζ * rotm θ).re = ζ.re * Real.cos θ + ζ.im * Real.sin θ := by
  simp [rotm, Complex.mul_re]

theorem rotm_im (ζ : ℂ) (θ : ℝ) : (ζ * rotm θ).im = ζ.im * Real.cos θ - ζ.re * Real.sin θ := by
  simp [rotm, Complex.mul_im]; ring

theorem arg_add_of_xi {ζ : ℂ} {θ : ℝ} (hξ : 0 < (ζ * rotm θ).re)
    (hθ : -π < (ζ * rotm θ).arg + θ ∧ (ζ * rotm θ).arg + θ ≤ π) :
    ζ.arg = (ζ * rotm θ).arg + θ := by
  have hr := Complex.norm_mul_cos_arg (ζ * rotm θ)
  have hi := Complex.norm_mul_sin_arg (ζ * rotm θ)
  have h1 := rotm_re ζ θ
  have h2 := rotm_im ζ θ
  set ξ := ζ * rotm θ with hξdef
  set a := ξ.arg with ha
  have hsc := Real.sin_sq_add_cos_sq θ
  have c1 : ζ.re = ξ.re * Real.cos θ - ξ.im * Real.sin θ := by
    rw [h1, h2]; linear_combination (-ζ.re) * hsc
  have c2 : ζ.im = ξ.im * Real.cos θ + ξ.re * Real.sin θ := by
    rw [h1, h2]; linear_combination (-ζ.im) * hsc
  have hζ : ζ = ((‖ξ‖ : ℝ) : ℂ) * (((Real.cos (a + θ) : ℝ) : ℂ) +
      ((Real.sin (a + θ) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [c1, ← hr, ← hi]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_im, Complex.add_im]
      rw [Real.cos_add]; ring
    · rw [c2, ← hr, ← hi]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_im, Complex.add_im]
      rw [Real.sin_add]; ring
  rw [Complex.ofReal_cos, Complex.ofReal_sin] at hζ
  have hnn : 0 < ‖ξ‖ := by
    rcases (norm_nonneg ξ).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ξ = 0 := norm_eq_zero.mp h.symm
      rw [this] at hξ; simp at hξ
  have := Complex.arg_mul_cos_add_sin_mul_I hnn (θ := a + θ) ⟨hθ.1, hθ.2⟩
  rw [← hζ] at this
  exact this

/-- A point of the cone of slope `tan β` around the positive axis of the frame `· * rotm θ` has its
angle within `β` of `θ`. -/
theorem arg_mem_of_cone {ζ : ℂ} {θ β : ℝ} (hβ0 : 0 < β) (hθ1 : -π < θ - β) (hθ2 : θ + β ≤ π)
    (hre : 0 < (ζ * rotm θ).re) (hc : |(ζ * rotm θ).im| ≤ Real.tan β * (ζ * rotm θ).re) :
    θ - β ≤ ζ.arg ∧ ζ.arg ≤ θ + β := by
  set ξ := ζ * rotm θ with hξdef
  have hp := Real.pi_pos
  have hlt : |ξ.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan ξ.arg = ξ.im / ξ.re := Complex.tan_arg ξ
  have hab : |Real.tan ξ.arg| ≤ Real.tan β := by
    rw [htan, abs_div, abs_of_pos hre, div_le_iff₀ hre]; exact hc
  have hβ1 : -β ≤ ξ.arg ∧ ξ.arg ≤ β := by
    have hbl := abs_lt.mp hlt
    constructor
    · by_contra h
      push Not at h
      have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hbl.1]) (by linarith) h
      rw [Real.tan_neg] at this
      linarith [neg_abs_le (Real.tan ξ.arg)]
    · by_contra h
      push Not at h
      have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [abs_nonneg ξ.arg, neg_abs_le ξ.arg]) hbl.2 h
      linarith [le_abs_self (Real.tan ξ.arg)]
  have := arg_add_of_xi hre ⟨by linarith [hβ1.1], by linarith [hβ1.2]⟩
  constructor <;> linarith [hβ1.1, hβ1.2]

/-- The cone of slope `tan β` of a point whose angle is within `β` of `θ`. -/
theorem cone_of_arg_le {ζ : ℂ} (hζ : ζ ≠ 0) {θ β : ℝ} (hβ : β < π / 2) (h : |ζ.arg - θ| ≤ β) :
    0 < (ζ * rotm θ).re ∧ |(ζ * rotm θ).im| ≤ Real.tan β * (ζ * rotm θ).re := by
  have hp := Real.pi_pos
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  obtain ⟨hre, him⟩ := xi_polar ζ θ
  set φ := ζ.arg - θ with hφ
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans h
  have hφ2 : |φ| < π / 2 := lt_of_le_of_lt h hβ
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ2)
  rw [hre, him]
  refine ⟨by positivity, ?_⟩
  have hsin : |Real.sin φ| ≤ Real.tan β * Real.cos φ := by
    have e : Real.sin φ = Real.tan φ * Real.cos φ := by
      rw [Real.tan_eq_sin_div_cos]; field_simp
    rw [e, abs_mul, abs_of_pos hcos]
    have htb : |Real.tan φ| ≤ Real.tan β := by
      have hφβ := abs_le.mp h
      have hmono : MonotoneOn Real.tan (Set.Ioo (-(π / 2)) (π / 2)) := Real.strictMonoOn_tan.monotoneOn
      rcases le_total 0 φ with h0 | h0
      · rw [abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (abs_lt.mp hφ2).2.le)]
        exact hmono ⟨by linarith [(abs_lt.mp hφ2).1], (abs_lt.mp hφ2).2⟩ ⟨by linarith [(abs_lt.mp hφ2).1, hβ0], hβ⟩ hφβ.2
      · rw [abs_of_nonpos (Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le h0 (abs_lt.mp hφ2).1.le), ← Real.tan_neg]
        exact hmono ⟨by linarith [(abs_lt.mp hφ2).2], by linarith [(abs_lt.mp hφ2).1]⟩ ⟨by linarith [hβ0, hφβ.1], hβ⟩ (by linarith [hφβ.1])
    exact mul_le_mul_of_nonneg_right htb hcos.le
  rw [abs_mul, abs_of_pos hn]
  nlinarith

end AhlbergHoffman.A2.PartB.Late
