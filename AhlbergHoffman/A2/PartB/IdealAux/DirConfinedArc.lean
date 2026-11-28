/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Dir
import Mathlib.Tactic.Linarith

/-!
# Angular convexity of small balls away from west (B05D3)

A ball of radius below one meets the unit circle in an open arc of width below `π`. If the arc
misses the west direction, it is an interval in the angle measured from west. This is the
hypothesis `hO` of `dir_meets_of_bracket`, restricted to unit vectors.
-/

@[expose] public section

open Real

namespace AhlbergHoffman.A2.PartB

/-- Step A: an arc point near the centre direction and away from west does not wrap. -/
theorem abs_sub_lt_of_cos {θ φ c₀ : ℝ} (hc : 0 < c₀) (hθ : -π < θ ∧ θ ≤ π)
    (hφ : -π < φ ∧ φ ≤ π) (hw : cos (π - φ) ≤ c₀) (h : c₀ < cos (θ - φ)) :
    |θ - φ| < π / 2 := by
  have hp := Real.pi_pos
  by_contra hcon
  rw [not_lt] at hcon
  rcases le_abs'.mp hcon with hneg | hpos
  · -- `θ - φ ≤ -π/2`
    have h32 : θ - φ < -(3 * π / 2) := by
      by_contra hnot
      rw [not_lt] at hnot
      have : cos (θ - φ) ≤ 0 := by
        have e : cos (θ - φ) = -cos (θ - φ + π) := by rw [Real.cos_add_pi]; ring
        have : 0 ≤ cos (θ - φ + π) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith
      linarith
    have e : cos (θ - φ) = cos ((θ - φ) + 2 * π) := (Real.cos_add_two_pi _).symm
    have h1 : cos ((θ - φ) + 2 * π) ≤ cos (π - φ) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    linarith
  · have h32 : 3 * π / 2 < θ - φ := by
      by_contra hnot
      rw [not_lt] at hnot
      have : cos (θ - φ) ≤ 0 := by
        have e : cos (θ - φ) = -cos (θ - φ - π) := by rw [Real.cos_sub_pi]; ring
        have : 0 ≤ cos (θ - φ - π) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith
      linarith
    have e : cos (θ - φ) = cos (2 * π - (θ - φ)) := by
      rw [Real.cos_two_pi_sub]
    have h1 : cos (2 * π - (θ - φ)) ≤ cos (π + φ) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h2 : cos (π + φ) = cos (π - φ) := by
      rw [Real.cos_pi_sub, add_comm, Real.cos_add_pi]
    linarith


/-- Step B: the arc `{θ | c₀ < cos (θ - φ)}` away from west is an interval in the angle. -/
theorem cos_arc_convex {θ₁ θ₂ θ₃ φ c₀ : ℝ} (hc : 0 < c₀) (h1 : -π < θ₁ ∧ θ₁ ≤ π)
    (h2 : -π < θ₂ ∧ θ₂ ≤ π) (hφ : -π < φ ∧ φ ≤ π) (hw : cos (π - φ) ≤ c₀)
    (h13 : θ₁ ≤ θ₃) (h32 : θ₃ ≤ θ₂) (c1 : c₀ < cos (θ₁ - φ)) (c2 : c₀ < cos (θ₂ - φ)) :
    c₀ < cos (θ₃ - φ) := by
  have hp := Real.pi_pos
  have a1 := abs_lt.mp (abs_sub_lt_of_cos hc h1 hφ hw c1)
  have a2 := abs_lt.mp (abs_sub_lt_of_cos hc h2 hφ hw c2)
  rcases le_total (θ₃ - φ) 0 with h | h
  · refine c1.trans_le ?_
    have : cos (-(θ₃ - φ)) ≥ cos (-(θ₁ - φ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_neg, Real.cos_neg] at this
    exact this
  · refine c2.trans_le ?_
    exact Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith) (by linarith)

/-- For unit `z` and nonzero `p`, `‖z - p‖² = 1 + ‖p‖² - 2‖p‖ cos (arg z - arg p)`. -/
theorem norm_sub_sq_unit {z p : ℂ} (hz : ‖z‖ = 1) :
    ‖z - p‖ ^ 2 = 1 + ‖p‖ ^ 2 - 2 * ‖p‖ * cos (z.arg - p.arg) := by
  have hzc := Complex.norm_mul_cos_arg z
  have hzs := Complex.norm_mul_sin_arg z
  have hpc := Complex.norm_mul_cos_arg p
  have hps := Complex.norm_mul_sin_arg p
  rw [hz, one_mul] at hzc hzs
  rw [Complex.sq_norm, Complex.normSq_apply, Real.cos_sub]
  have e1 : (z - p).re = cos z.arg - ‖p‖ * cos p.arg := by rw [Complex.sub_re, ← hzc, ← hpc]
  have e2 : (z - p).im = sin z.arg - ‖p‖ * sin p.arg := by rw [Complex.sub_im, ← hzs, ← hps]
  rw [e1, e2]
  have := Real.sin_sq_add_cos_sq z.arg
  have := Real.sin_sq_add_cos_sq p.arg
  nlinarith [Real.sin_sq_add_cos_sq z.arg, Real.sin_sq_add_cos_sq p.arg]

/-- **Angular convexity of a small ball away from west (complex form).** -/
theorem ball_arg_convex {p : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hw : r ≤ ‖(-1 : ℂ) - p‖)
    {z₁ z₂ z₃ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1)
    (m1 : ‖z₁ - p‖ < r) (m2 : ‖z₂ - p‖ < r) (a13 : z₁.arg ≤ z₃.arg) (a32 : z₃.arg ≤ z₂.arg) :
    ‖z₃ - p‖ < r := by
  have hp := Real.pi_pos
  have hρ : 0 < ‖p‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp at m1
    linarith
  set ρ := ‖p‖ with hρdef
  set φ := p.arg
  have bd : ∀ z : ℂ, -π < z.arg ∧ z.arg ≤ π := fun z =>
    ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  have key : ∀ z : ℂ, ‖z‖ = 1 → (‖z - p‖ < r ↔ (1 + ρ ^ 2 - r ^ 2) / (2 * ρ) < cos (z.arg - φ)) := by
    intro z hz
    have e := norm_sub_sq_unit (p := p) hz
    rw [div_lt_iff₀ (by positivity)]
    constructor
    · intro h
      have : ‖z - p‖ ^ 2 < r ^ 2 := by gcongr
      nlinarith
    · intro h
      have : ‖z - p‖ ^ 2 < r ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hr0.le this
  have hn1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have harg : (-1 : ℂ).arg = π := Complex.arg_neg_one
  have hwk : ¬ ‖(-1 : ℂ) - p‖ < r := not_lt.2 hw
  rw [key _ hn1, harg, not_lt] at hwk
  set c₀ := (1 + ρ ^ 2 - r ^ 2) / (2 * ρ)
  have hc : 0 < c₀ := by
    apply div_pos _ (by positivity)
    nlinarith
  rw [key _ h3]
  rw [key _ h1] at m1
  rw [key _ h2] at m2
  exact cos_arc_convex hc (bd z₁) (bd z₂) (bd p) hwk a13 a32 m1 m2


open AhlbergHoffman.A2.PartB.Late in
/-- **Angular convexity of a small ball away from west** (the hypothesis `hO` of
`dir_meets_of_bracket`): if no point of the ball is mapped by `A` to the complex number `-1`, the
ball has radius below one, and unit vectors `u, w` lie in it, then every unit `v` with `angW`
between those of `u` and `w` lies in it. -/
theorem ball_angW_convex (A : Plane ≃ₗᵢ[ℝ] Plane) {q : Plane} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hw : ∀ u : Plane, toC (A u) = -1 → u ∉ Metric.ball q r) :
    ∀ u ∈ Metric.ball q r, ‖u‖ = 1 → ∀ w ∈ Metric.ball q r, ‖w‖ = 1 → ∀ v : Plane, ‖v‖ = 1 →
      angW A u ≤ angW A v → angW A v ≤ angW A w → v ∈ Metric.ball q r := by
  have hnorm : ∀ x : Plane, ‖toC (A x)‖ = ‖x‖ := fun x => by rw [norm_toC, A.norm_map]
  have hd : ∀ x : Plane, dist x q = ‖toC (A x) - toC (A q)‖ := fun x => by
    rw [dist_eq_norm, ← toC_sub, norm_toC, ← map_sub, A.norm_map]
  have hmem : ∀ x : Plane, x ∈ Metric.ball q r ↔ ‖toC (A x) - toC (A q)‖ < r := fun x => by
    rw [Metric.mem_ball, hd]
  have hw1 : r ≤ ‖(-1 : ℂ) - toC (A q)‖ := by
    have h0 : toC (A (A.symm !₂[(-1 : ℝ), 0])) = -1 := by
      rw [A.apply_symm_apply]
      apply Complex.ext <;> simp [toC]
    have := hw _ h0
    rw [hmem, h0, not_lt] at this
    exact this
  intro u hu hu1 w hw' hw1' v hv huv hvw
  rw [hmem] at hu hw' ⊢
  exact ball_arg_convex hr0 hr1 hw1 ((hnorm u).trans hu1) ((hnorm w).trans hw1')
    ((hnorm v).trans hv) hu hw' (by unfold angW at huv; linarith) (by unfold angW at hvw; linarith)

end AhlbergHoffman.A2.PartB
