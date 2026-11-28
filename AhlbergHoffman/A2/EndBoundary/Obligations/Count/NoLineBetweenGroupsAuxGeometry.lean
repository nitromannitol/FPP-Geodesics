/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Directions
public import AhlbergHoffman.R418.Basic.Plane
public import Mathlib.Algebra.Module.Torsion.Free

/-! # A line avoiding a row direction has bounded positive row visits -/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem noLine_row_injective (o τ : ℤ × ℤ) (hτ : τ ≠ 0) :
    Function.Injective (fun i : ℤ => o + i • τ) := by
  intro i j hij
  exact smul_left_injective ℤ hτ (add_left_cancel hij)

/-- Normalized points on the positive end of a lattice row converge to its direction. -/
theorem noLine_row_direction (o τ : ℤ × ℤ) (hτ : τ ≠ 0) :
    Tendsto (fun i : ℤ => unitDir (o + i • τ)) atTop (𝓝 (unitDir τ)) := by
  have hτp : toPlane τ ≠ 0 := Shape.toPlane_ne_zero hτ
  have hscale : Tendsto (fun i : ℤ => (i : ℝ)⁻¹ • toPlane (o + i • τ))
      atTop (𝓝 (toPlane τ)) := by
    have hzero : Tendsto (fun i : ℤ => (i : ℝ)⁻¹ • toPlane o) atTop (𝓝 (0 : Plane)) := by
      simpa only [zero_smul, Function.comp_apply] using
        ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
          (tendsto_intCast_atTop_atTop : Tendsto (fun i : ℤ => (i : ℝ)) atTop atTop)).smul_const (toPlane o)
    have hsum := hzero.add_const (toPlane τ)
    simp only [zero_add] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with i hi
    rw [R418.toPlane_add, R418.toPlane_zsmul, smul_add, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hi : (i : ℝ) ≠ 0), one_smul]
  have hcont : ContinuousAt (fun x : Plane => ‖x‖⁻¹ • x) (toPlane τ) :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hτp)).smul continuousAt_id
  apply (hcont.tendsto.comp hscale).congr'
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with i hi
  have hiR : 0 < (i : ℝ) := by exact_mod_cast hi
  simp only [Function.comp_apply, unitDir, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hiR, mul_inv_rev, inv_inv, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hiR.ne', mul_one]

/-- Escape of a composition forces escape of its argument. -/
theorem noLine_escape_parameter {α β : Type*} {f : α → β} {t : ℕ → α}
    (h : Tendsto (fun n => f (t n)) atTop cofinite) : Tendsto t atTop cofinite := by
  apply hasBasis_cofinite.tendsto_right_iff.2
  intro S hS
  filter_upwards [h.eventually (hS.image f).compl_mem_cofinite] with n hn htn
  exact hn (mem_image_of_mem f htn)

/-- The row direction is in one arm whenever a line visits arbitrarily large row indices. -/
theorem noLine_bddAbove_row_visits (q : ℤ → ℤ × ℤ) (o τ : ℤ × ℤ) (hτ : τ ≠ 0)
    (hf : unitDir τ ∉ dir (fun k : ℕ => q k))
    (hb : unitDir τ ∉ dir (fun k : ℕ => q (-(k : ℤ)))) :
    BddAbove {i : ℤ | o + i • τ ∈ range q} := by
  classical
  by_contra hbound
  have hex : ∀ n : ℕ, ∃ i : ℤ, o + i • τ ∈ range q ∧ (n : ℤ) < i :=
    fun n => not_bddAbove_iff.1 hbound n
  choose i hi hin using hex
  choose t ht using hi
  have hitop : Tendsto i atTop atTop := by
    apply tendsto_atTop_mono (fun n => (hin n).le) tendsto_natCast_atTop_atTop
  have hrow : Tendsto (fun n => o + i n • τ) atTop cofinite :=
    (noLine_row_injective o τ hτ).tendsto_cofinite.comp (hitop.mono_right atTop_le_cofinite)
  have htcof : Tendsto t atTop cofinite := noLine_escape_parameter (hrow.congr fun n => (ht n).symm)
  have hlim : Tendsto (fun n => unitDir (q (t n))) atTop (𝓝 (unitDir τ)) := by
    exact ((noLine_row_direction o τ hτ).comp hitop).congr fun n => congrArg unitDir (ht n).symm
  have hnorm : ‖unitDir τ‖ = 1 := by
    rw [unitDir, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hτ))]
  have hbi : unitDir τ ∈ biDir q :=
    ⟨hnorm, MapClusterPt.of_comp htcof hlim.mapClusterPt⟩
  exact (Main.mem_dir_arm_of_mem_biDir q (unitDir τ) hbi).elim hf hb

end AhlbergHoffman.A2.Prescribed
