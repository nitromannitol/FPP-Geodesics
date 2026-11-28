/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAux
public import AhlbergHoffman.Statements.UnitDir
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Directions relative to moving centers
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Normalizing commutes with positive rescaling. -/
theorem radial_normalize_smul (r : ℝ) (hr : 0 < r) (v : Plane) :
    ‖r⁻¹ • v‖⁻¹ • (r⁻¹ • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_inv_rev, inv_inv,
    smul_smul]
  congr 1
  field_simp

/-- A rescaled displacement tending to a unit vector escapes to infinity in that direction. -/
theorem radial_direction_of_scaled {R : ℕ → ℝ} {a : ℕ → ℤ × ℤ} {v : Plane}
    (hR : Tendsto R atTop atTop) (hv : ‖v‖ = 1)
    (ha : Tendsto (fun n => (R n)⁻¹ • toPlane (a n)) atTop (𝓝 v)) :
    Tendsto (fun n => ‖toPlane (a n)‖) atTop atTop ∧
      Tendsto (fun n => unitDir (a n)) atTop (𝓝 v) := by
  have hpos := hR.eventually (eventually_gt_atTop 0)
  have hnorm : Tendsto (fun n => ‖(R n)⁻¹ • toPlane (a n)‖) atTop (𝓝 1) := by
    simpa only [hv] using ha.norm
  constructor
  · apply tendsto_atTop_mono' atTop _ (hR.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hnorm.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hpos] with n hn hRn
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRn, inv_mul_eq_div,
      lt_div_iff₀ hRn] at hn
    exact hn.le
  · have h := (hnorm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).smul ha
    simp only [inv_one, one_smul] at h
    apply h.congr'
    filter_upwards [hpos] with n hn
    exact radial_normalize_smul (R n) hn (toPlane (a n))

/-- A point in a linear box is negligible on a scale growing faster than that box. -/
theorem radial_small_on_terminal_scale {R : ℕ → ℝ} {c z : ℕ → ℤ × ℤ}
    (hR : Tendsto R atTop atTop)
    (hc : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (c n)‖ ≤ C * R n)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop) :
    Tendsto (fun n => ‖toPlane (z n)‖⁻¹ • toPlane (c n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc
  have hRpos := hR.eventually (eventually_gt_atTop 0)
  have hzpos := hz.eventually (eventually_gt_atTop 0)
  have hbound : ∀ᶠ n in atTop, ‖toPlane (c n)‖ / R n ≤ C := by
    filter_upwards [hC, hRpos] with n hn hRn
    exact (div_le_iff₀ hRn).2 hn
  have hzero := tendsto_bdd_div_atTop_nhds_zero
    (b := 0) (B := C)
    (hRpos.mono fun n hn => div_nonneg (norm_nonneg (toPlane (c n))) hn.le) hbound hz
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply hzero.congr'
  filter_upwards [hRpos, hzpos] with n hRn hzn
  have hz0 : 0 < ‖toPlane (z n)‖ := ((div_pos_iff.mp hzn).resolve_right (fun h => (not_lt_of_ge hRn.le) h.2)).1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz0, inv_mul_eq_div]
  field_simp

/-- Translating a distant terminal by an `O(R)` center preserves its limiting direction
and makes its distance from that center tend to infinity. -/
theorem radial_terminal_shift {R : ℕ → ℝ} {c z : ℕ → ℤ × ℤ} {u : Plane}
    (hR : Tendsto R atTop atTop) (hu : ‖u‖ = 1)
    (hc : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (c n)‖ ≤ C * R n)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) :
    Tendsto (fun n => ‖toPlane (z n - c n)‖) atTop atTop ∧
      Tendsto (fun n => unitDir (z n - c n)) atTop (𝓝 u) := by
  have hnorm : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hR
    filter_upwards [hR.eventually (eventually_gt_atTop 0),
      hz.eventually (eventually_ge_atTop 1)] with n hRn hzn
    simpa only [one_mul] using (le_div_iff₀ hRn).1 hzn
  have hsmall := radial_small_on_terminal_scale hR hc hz
  apply radial_direction_of_scaled hnorm hu
  have hd := hzu.sub hsmall
  simpa only [sub_zero, unitDir, R418.toPlane_sub, smul_sub] using hd

/-- A center within `o(R)` of the start sees the rear endpoint in direction `-u`. -/
theorem radial_rear_shift {R : ℕ → ℝ} {x p c : ℕ → ℤ × ℤ} {u : Plane}
    (hR : Tendsto R atTop atTop) (hu : ‖u‖ = 1)
    (hp : Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u))
    (hc : Tendsto (fun n => (R n)⁻¹ • (toPlane (c n) - toPlane (x n))) atTop (𝓝 0)) :
    Tendsto (fun n => ‖toPlane (p n - c n)‖) atTop atTop ∧
      Tendsto (fun n => unitDir (p n - c n)) atTop (𝓝 (-u)) := by
  apply radial_direction_of_scaled hR (by simpa only [norm_neg] using hu)
  have h := (hp.add hc).neg
  simp only [add_zero] at h
  convert h using 1
  funext n
  rw [R418.toPlane_sub, ← smul_add, ← smul_neg]
  congr 1
  abel

end AhlbergHoffman.A2.Prescribed
