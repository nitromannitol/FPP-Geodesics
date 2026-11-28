/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake

/-!
# Angular windows and superlevel arcs (B07H)

Complex-number facts for the angular convexity step of `PlanarHitConv`.
-/

@[expose] public section

open Complex Real

namespace AhlbergHoffman.A2.PartB.B07H

/-- Arguments of the nonzero points of a closed half-plane with inner normal of positive real part
lie in a window of length `π`. -/
theorem arg_window {n ζ : ℂ} (hn : 0 < n.re) (hζ : ζ ≠ 0)
    (h : 0 ≤ ζ.re * n.re + ζ.im * n.im) :
    n.arg - π / 2 ≤ ζ.arg ∧ ζ.arg ≤ n.arg + π / 2 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hφ := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hn)
  have hφ' := abs_lt.mp hφ
  have hθ1 := Complex.neg_pi_lt_arg ζ
  have hθ2 := Complex.arg_le_pi ζ
  have hzpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hcos : 0 ≤ Real.cos (ζ.arg - n.arg) := by
    have e : ζ.re * n.re + ζ.im * n.im = ‖ζ‖ * ‖n‖ * Real.cos (ζ.arg - n.arg) := by
      rw [Real.cos_sub, ← Complex.norm_mul_cos_arg ζ, ← Complex.norm_mul_cos_arg n,
        ← Complex.norm_mul_sin_arg ζ, ← Complex.norm_mul_sin_arg n]
      ring
    rw [e] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hzpos hnpos)
  constructor
  · by_contra hlt
    push Not at hlt
    have : Real.cos (n.arg - ζ.arg) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hφ'.2])
    rw [← Real.cos_neg, neg_sub] at hcos
    linarith
  · by_contra hlt
    push Not at hlt
    have : Real.cos (ζ.arg - n.arg) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hφ'.1])
    linarith

/-- The cross product of two points with arguments `θ₁ ≤ θ₂ ≤ θ₁ + π` is nonnegative. -/
theorem cross_nonneg_of_arg {z w : ℂ} (hle : z.arg ≤ w.arg) (hπ : w.arg ≤ z.arg + π) :
    0 ≤ z.re * w.im - z.im * w.re := by
  have e : z.re * w.im - z.im * w.re = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_cos_arg w,
      ← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_sin_arg w]
    ring
  rw [e]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := w.arg - z.arg) (by linarith) (by linarith)
  positivity

theorem cross_eq_zero_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hle : z.arg ≤ w.arg)
    (hπ : w.arg ≤ z.arg + π) (h0 : z.re * w.im - z.im * w.re = 0) :
    w.arg = z.arg ∨ w.arg = z.arg + π := by
  have e : z.re * w.im - z.im * w.re = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_cos_arg w,
      ← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_sin_arg w]
    ring
  rw [e] at h0
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hs : Real.sin (w.arg - z.arg) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_pos hzn hwn).ne'
    · exact h
  by_contra hcon
  push Not at hcon
  have hpos : 0 < w.arg - z.arg := by
    rcases hle.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hcon.1
  have hlt : w.arg - z.arg < π := by
    rcases hπ.lt_or_eq with h | h
    · linarith
    · exact absurd h hcon.2
  have := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  linarith

/-- Unit vectors in a window of length `π` between two points of the superlevel set `{⟨·, c⟩ > k}`,
`k > 0`, stay in it. -/
theorem dot_between {z w v c : ℂ} {k : ℝ} (hk : 0 < k) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hv : ‖v‖ = 1) (h1 : k < z.re * c.re + z.im * c.im) (h2 : k < w.re * c.re + w.im * c.im)
    (hzv : z.arg ≤ v.arg) (hvw : v.arg ≤ w.arg) (hwz : w.arg ≤ z.arg + π) :
    k < v.re * c.re + v.im * c.im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have c1 := cross_nonneg_of_arg hzv (by linarith)
  have c2 := cross_nonneg_of_arg hvw (by linarith)
  have c2' : 0 ≤ v.re * w.im - v.im * w.re := c2
  have c3 := cross_nonneg_of_arg (hzv.trans hvw) hwz
  rcases c3.lt_or_eq with hpos | hzero
  · set D := z.re * w.im - z.im * w.re with hD
    set α : ℝ := (v.re * w.im - v.im * w.re) / D with hα
    set β : ℝ := (z.re * v.im - z.im * v.re) / D with hβ
    have hα0 : 0 ≤ α := div_nonneg c2' hpos.le
    have hβ0 : 0 ≤ β := div_nonneg c1 hpos.le
    have hvre : v.re = α * z.re + β * w.re := by
      rw [hα, hβ]; field_simp; ring
    have hvim : v.im = α * z.im + β * w.im := by
      rw [hα, hβ]; field_simp; ring
    have hvc : v = (α : ℂ) * z + (β : ℂ) * w :=
      Complex.ext (by simp [hvre]) (by simp [hvim])
    have hsum : 1 ≤ α + β := by
      have : ‖v‖ ≤ ‖(α : ℂ) * z‖ + ‖(β : ℂ) * w‖ := by
        rw [hvc]; exact norm_add_le _ _
      rw [norm_mul, norm_mul, hz, hw, hv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hα0, Real.norm_of_nonneg hβ0] at this
      linarith
    have : v.re * c.re + v.im * c.im =
        α * (z.re * c.re + z.im * c.im) + β * (w.re * c.re + w.im * c.im) := by
      rw [hvre, hvim]; ring
    rw [this]
    have e3 : k ≤ (α + β) * k := le_mul_of_one_le_left hk.le hsum
    rcases hα0.lt_or_eq with hp | hp
    · linarith only [e3, mul_pos hp (sub_pos.mpr h1), mul_nonneg hβ0 (sub_pos.mpr h2).le]
    · rcases hβ0.lt_or_eq with hq | hq
      · linarith only [e3, mul_pos hq (sub_pos.mpr h2),
          mul_eq_zero_of_left hp.symm (z.re * c.re + z.im * c.im - k)]
      · rw [← hp, ← hq] at hsum; norm_num at hsum
  · rcases cross_eq_zero_arg hz0 hw0 (hzv.trans hvw) hwz hzero.symm with he | he
    · have : v.arg = z.arg := by linarith
      have hvz : v = z := Complex.ext_norm_arg (by rw [hz, hv]) this
      rw [hvz]; exact h1
    · have hzc : Real.cos z.arg = z.re := by simpa [hz] using Complex.norm_mul_cos_arg z
      have hzs : Real.sin z.arg = z.im := by simpa [hz] using Complex.norm_mul_sin_arg z
      have hwre : w.re = -z.re := by
        have := Complex.norm_mul_cos_arg w
        rw [hw, he, Real.cos_add_pi, hzc] at this; linarith
      have hwim : w.im = -z.im := by
        have := Complex.norm_mul_sin_arg w
        rw [hw, he, Real.sin_add_pi, hzs] at this; linarith
      rw [hwre, hwim] at h2
      linarith only [hk, h1, h2]

end AhlbergHoffman.A2.PartB.B07H
