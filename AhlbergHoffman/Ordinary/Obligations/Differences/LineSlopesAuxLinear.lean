/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Plane
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Opposite slopes on a line: a linear form that is bounded above is zero

Source: Part I, Section 7 (test positive and negative multiples of the
coordinate vectors).

If a function `F` on the lattice is bounded above and is `φ(y) + o(|y|)` for a continuous linear form `φ` on the
plane, then `φ = 0`: testing along the rays `n • v` gives `φ v ≤ 0` for every lattice vector `v`, hence (using `-v`)
`φ v = 0`, and the lattice vectors `(1, 0)`, `(0, 1)` span the plane.
-/

public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.LineSlopesAux

/-- Lattice vectors scale linearly in the plane. -/
theorem toPlane_nsmul (n : ℕ) (z : ℤ × ℤ) : toPlane (n • z) = (n : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A nonzero lattice vector is a nonzero vector of the plane. -/
theorem toPlane_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : toPlane v ≠ 0 := by
  intro h
  apply hv
  have h0 : ((toPlane v) 0 : ℝ) = 0 := by rw [h]; rfl
  have h1 : ((toPlane v) 1 : ℝ) = 0 := by rw [h]; rfl
  simp only [toPlane] at h0 h1
  simp at h0 h1
  exact Prod.ext h0 h1

/-- The multiples `n • v` of a nonzero lattice vector escape every finite set. -/
theorem tendsto_nsmul_cofinite {v : ℤ × ℤ} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => n • v) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  refine Function.Injective.tendsto_cofinite (fun a b hab => ?_)
  have h1 : (a : ℤ) * v.1 = (b : ℤ) * v.1 := by simpa using congrArg Prod.fst hab
  have h2 : (a : ℤ) * v.2 = (b : ℤ) * v.2 := by simpa using congrArg Prod.snd hab
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
    exact_mod_cast mul_right_cancel₀ hv2 h2
  · exact_mod_cast mul_right_cancel₀ hv1 h1

/-- If `F ≤ C` and `F = φ + o(|y|)` along the lattice, then `φ v ≤ 0` for every lattice vector `v`. -/
theorem apply_toPlane_le_zero (φ : Plane →L[ℝ] ℝ) (F : ℤ × ℤ → ℝ) (C : ℝ) (hF : ∀ y, F y ≤ C)
    (hlin : Tendsto (fun y : ℤ × ℤ => |F y - φ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (v : ℤ × ℤ) : φ (toPlane v) ≤ 0 := by
  by_cases hv : v = 0
  · subst hv
    have : toPlane (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp [toPlane]
    simp [this]
  have ha : 0 < ‖toPlane v‖ := norm_pos_iff.2 (toPlane_ne_zero hv)
  set a : ℝ := ‖toPlane v‖ with ha_def
  have hlim : Tendsto (fun n : ℕ => |F (n • v) - (n : ℝ) * φ (toPlane v)| / ((n : ℝ) * a)) atTop (𝓝 0) := by
    refine (hlin.comp (tendsto_nsmul_cofinite hv)).congr fun n => ?_
    simp only [Function.comp, toPlane_nsmul, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      Nat.abs_cast, ha_def]
  have hlow : Tendsto (fun n : ℕ => (φ (toPlane v) - C * (n : ℝ)⁻¹) / a) atTop
      (𝓝 ((φ (toPlane v) - C * 0) / a)) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul C)).div_const a
  have hle : ∀ᶠ n : ℕ in atTop, (φ (toPlane v) - C * (n : ℝ)⁻¹) / a ≤
      |F (n • v) - (n : ℝ) * φ (toPlane v)| / ((n : ℝ) * a) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hna : 0 < (n : ℝ) * a := mul_pos hn' ha
    have e : (φ (toPlane v) - C * (n : ℝ)⁻¹) / a = ((n : ℝ) * φ (toPlane v) - C) / ((n : ℝ) * a) := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hna.le
    have h1 := hF (n • v)
    have h2 := neg_abs_le (F (n • v) - (n : ℝ) * φ (toPlane v))
    linarith
  have := le_of_tendsto_of_tendsto hlow hlim hle
  rw [mul_zero, sub_zero] at this
  exact (div_nonpos_iff.1 this).elim (fun h => absurd h.2 (not_le.2 ha)) (fun h => h.1)

/-- A continuous linear form on the plane vanishing on all lattice points is zero. -/
theorem eq_zero_of_apply_toPlane (φ : Plane →L[ℝ] ℝ) (h : ∀ v : ℤ × ℤ, φ (toPlane v) = 0) :
    φ = 0 := by
  ext x
  have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [hx, map_add, map_smul, map_smul, h, h]
  simp

/-- **Bounded above forces zero.** If `F ≤ C` on the lattice and `F = φ + o(|y|)`, then `φ = 0`. -/
theorem eq_zero_of_le_of_tendsto (φ : Plane →L[ℝ] ℝ) (F : ℤ × ℤ → ℝ) (C : ℝ) (hF : ∀ y, F y ≤ C)
    (hlin : Tendsto (fun y : ℤ × ℤ => |F y - φ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)) :
    φ = 0 := by
  refine eq_zero_of_apply_toPlane φ fun v => le_antisymm (apply_toPlane_le_zero φ F C hF hlin v) ?_
  have h := apply_toPlane_le_zero φ F C hF hlin (-v)
  have e : toPlane (-v) = -toPlane v := by ext i; fin_cases i <;> simp [toPlane]
  rw [e, map_neg] at h
  linarith

end AhlbergHoffman.Ordinary.LineSlopesAux
