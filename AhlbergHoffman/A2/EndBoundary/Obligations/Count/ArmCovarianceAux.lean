/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Translation and coalescence invariance of asymptotically linear Busemann functions

Helpers for `arm_properties_latticeShift`: the Busemann function of the translated path
`g - z` under the shifted weights `θ_z ω` is `B'(x, y) = B(x + z, y + z)`; asymptotic linearity
to a fixed form `r` is unaffected by this translation (the cocycle identity moves the base point,
and the resulting constants disappear after division by `|y|`); coalescing paths have the same
Busemann functions.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Translating the argument of a cocycle preserves asymptotic linearity to `r`: the constant
`B w 0 + r w` is absorbed after division by `‖y‖`. -/
theorem armCov_linear_translate {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsCocycle B)
    (r : Plane →L[ℝ] ℝ) (w : ℤ × ℤ)
    (h : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)) :
    Tendsto (fun y : ℤ × ℤ => |B w (y + w) - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  have hN : Tendsto (fun y : ℤ × ℤ => ‖toPlane y‖) cofinite atTop :=
    Shape.tendsto_norm_toPlane_cofinite
  have hshift : Tendsto (fun y : ℤ × ℤ => y + w) cofinite cofinite :=
    (Equiv.addRight w).injective.tendsto_cofinite
  have h1 : Tendsto (fun y : ℤ × ℤ =>
      |B 0 (y + w) - r (toPlane (y + w))| / ‖toPlane (y + w)‖) cofinite (𝓝 0) :=
    h.comp hshift
  have h2 : Tendsto (fun y : ℤ × ℤ => (‖toPlane y‖)⁻¹) cofinite (𝓝 0) :=
    hN.inv_tendsto_atTop
  set c : ℝ := B w 0 + r (toPlane w) with hc
  have hup : Tendsto (fun y : ℤ × ℤ =>
      |B 0 (y + w) - r (toPlane (y + w))| / ‖toPlane (y + w)‖ * (1 + ‖toPlane w‖) +
        |c| * (‖toPlane y‖)⁻¹) cofinite (𝓝 0) := by
    simpa using (h1.mul_const (1 + ‖toPlane w‖)).add (h2.const_mul |c|)
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hup
  filter_upwards [hN.eventually_ge_atTop 1, (hN.comp hshift).eventually_ge_atTop 1] with y hy hyw
  have hyw' : 1 ≤ ‖toPlane (y + w)‖ := hyw
  have hadd : toPlane (y + w) = toPlane y + toPlane w := R418.toPlane_add y w
  have hcoc := hB w 0 (y + w)
  have hid : B w (y + w) - r (toPlane y) =
      (B 0 (y + w) - r (toPlane (y + w))) + c := by
    rw [hc, hadd, map_add]
    linarith
  set E : ℝ := |B 0 (y + w) - r (toPlane (y + w))| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hNy : 0 < ‖toPlane y‖ := lt_of_lt_of_le one_pos hy
  have hNyw : 0 < ‖toPlane (y + w)‖ := lt_of_lt_of_le one_pos hyw'
  have hnorm : ‖toPlane (y + w)‖ ≤ (1 + ‖toPlane w‖) * ‖toPlane y‖ := by
    have := norm_add_le (toPlane y) (toPlane w)
    rw [← hadd] at this
    nlinarith [norm_nonneg (toPlane w)]
  have habs : |B w (y + w) - r (toPlane y)| ≤ E + |c| := by
    rw [hid]
    exact abs_add_le _ _
  have hE1 : E / ‖toPlane y‖ ≤ E / ‖toPlane (y + w)‖ * (1 + ‖toPlane w‖) := by
    rw [div_le_iff₀ hNy]
    have h3 : E = E / ‖toPlane (y + w)‖ * ‖toPlane (y + w)‖ := by
      field_simp
    have h4 : 0 ≤ E / ‖toPlane (y + w)‖ := div_nonneg hE0 hNyw.le
    calc E = E / ‖toPlane (y + w)‖ * ‖toPlane (y + w)‖ := h3
      _ ≤ E / ‖toPlane (y + w)‖ * ((1 + ‖toPlane w‖) * ‖toPlane y‖) :=
        mul_le_mul_of_nonneg_left hnorm h4
      _ = E / ‖toPlane (y + w)‖ * (1 + ‖toPlane w‖) * ‖toPlane y‖ := by ring
  calc |B w (y + w) - r (toPlane y)| / ‖toPlane y‖
      ≤ (E + |c|) / ‖toPlane y‖ := div_le_div_of_nonneg_right habs hNy.le
    _ = E / ‖toPlane y‖ + |c| * (‖toPlane y‖)⁻¹ := by
      rw [add_div, div_eq_mul_inv |c|]
    _ ≤ _ := by linarith

/-- The Busemann function of the translated path `g - z` under the shifted weights `θ_z ω`. -/
theorem armCov_isBusemann_shift_iff (ω : Config) (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (B' : ℤ × ℤ → ℤ × ℤ → ℝ) :
    IsBusemann (latticeShift z ω) (fun k => g k - z) B' ↔
      IsBusemann ω g (fun x y => B' (x - z) (y - z)) := by
  constructor
  · intro h x y
    have := h (x - z) (y - z)
    simpa only [passageTime_latticeShift, sub_add_cancel] using this
  · intro h x y
    have := h (x + z) (y + z)
    simpa only [passageTime_latticeShift, sub_add_cancel, add_sub_cancel_right] using this

/-- Asymptotic linearity to a fixed form `r` of the Busemann function is invariant under
translating the path by `z` and shifting the weights by `θ_z`. -/
theorem armCov_busemannLinearTo_shift_iff (ω : Config) (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (r : Plane →L[ℝ] ℝ) :
    BusemannLinearTo (latticeShift z ω) (fun k => g k - z) r ↔ BusemannLinearTo ω g r := by
  constructor
  · rintro ⟨B', hB', hlin⟩
    have hB := (armCov_isBusemann_shift_iff ω z g B').1 hB'
    refine ⟨fun x y => B' (x - z) (y - z), hB, ?_⟩
    have := armCov_linear_translate (isCocycle_of_isBusemann hB') r (-z) hlin
    simpa only [sub_eq_add_neg, zero_add] using this
  · rintro ⟨B, hB, hlin⟩
    refine ⟨fun x y => B (x + z) (y + z), ?_, ?_⟩
    · rw [armCov_isBusemann_shift_iff]
      simpa only [sub_add_cancel] using hB
    · have := armCov_linear_translate (isCocycle_of_isBusemann hB) r z hlin
      simpa only [zero_add] using this

/-- Asymptotic linearity of the Busemann function passes to a coalescing path. -/
theorem armCov_busemannLinearTo_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ} (hc : Coalesce g h) (hg : BusemannLinearTo ω g r) :
    BusemannLinearTo ω h r := by
  obtain ⟨B, hB, hlin⟩ := hg
  exact ⟨B, R418.IsBusemann.of_coalesce hB hc, hlin⟩

/-- Coalescence is symmetric. -/
theorem armCov_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

end AhlbergHoffman.A2.EndBoundary
