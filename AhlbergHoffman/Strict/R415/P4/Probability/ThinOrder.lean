/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinBox
import Mathlib.Tactic

/-! # Long approximately ordered pairs become directed cone increments -/

public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.P4

theorem direction_offset_bound (g : ThinGeometryData) {a B H F : ℝ}
    (ha : 0 ≤ a) (hB : a ≤ B) (hH : 0 ≤ H) (hF : 0 < F) :
    ‖(a*(H/F)) • (fun i => g.directions i 0) +
      (a*(F*H)) • (fun i => g.directions i 1)‖ ≤
      B*directionBound g*H*(F⁻¹+F) := by
  have h := norm_direction_combination g (a*(H/F)) (a*(F*H))
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
  calc _ ≤ directionBound g*(a*(H/F)+a*(F*H)) := h
    _ = a*directionBound g*H*(F⁻¹+F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
        (directionBound_pos g).le) hH) (by positivity)

/-- The radius is chosen before the matrix and before the two sites.
The only ordering assumption is the all-pairs error bound for this pair. -/
theorem thin_order_uniform (Λ : Submodule ℤ Plane) (g : ThinGeometryData)
    {B H b F r₀ : ℝ} (hB : 1 ≤ B) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hF : 1 ≤ F) (hr₀ : 0 ≤ r₀)
    (hbound : ∀ E ∈ g.matrices, ‖matrixMap E‖ ≤ B ∧
      thinScale g E ≤ B ∧ (thinScale g E)⁻¹ ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ E ∈ g.matrices, ∀ ψ : Λ ≃ Λ,
      (∀ z, ‖(ψ z : Plane)-matrixMap (thinMatrix g E F) z‖ ≤ b) →
      ∀ z w : Λ, (∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i) →
        R < ‖(w : Plane)-z‖ →
        (ψ w : Plane)-ψ z ∈ g.cone ∧ ∀ i, r₀ < (ψ w : Plane) i-(ψ z : Plane) i := by
  obtain ⟨ρ,hρ,hmargin⟩ := exists_cone_margin g.cone
    (fun i => g.directions i 0) (fun i => g.directions i 1)
    (g.interior_column 0) (g.interior_column 1)
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF
  let err := 2*b+B*directionBound g*H*(F⁻¹+F)
  have herr : 0 ≤ err := by
    have hV := (directionBound_pos g).le
    dsimp [err]
    positivity
  let s := (err+r₀+1)/ρ
  have hs0 : 0 < s := by dsimp [s]; positivity
  refine ⟨B*(B*F*s+2*H), by positivity, fun E hE ψ hψ z w hz hw => ?_⟩
  let x : Plane := E⁻¹ *ᵥ ((w : Plane)-z)
  let a := thinScale g E*((x 0+H)/F)
  let d := thinScale g E*(F*(x 1+H))
  have ha0 : 0 ≤ a := mul_nonneg (thinScale_pos g hE).le (div_nonneg (by linarith [hz 0]) hF0.le)
  have hd0 : 0 ≤ d := mul_nonneg (thinScale_pos g hE).le
    (mul_nonneg hF0.le (by linarith [hz 1]))
  have hcoeff : x 0+x 1+2*H ≤ B*F*(a+d) := by
    convert compression_coefficient_sum (thinScale_pos g hE) (hbound E hE).2.2 hF
      (show 0 ≤ x 0+H by linarith [hz 0]) (show 0 ≤ x 1+H by linarith [hz 1]) using 1; ring
  have hnorm := ordered_inverse_norm_le (g.matrix_det_pos E hE).ne'
    (hbound E hE).1 hB0.le hH ((w : Plane)-z) hz
  change ‖(w : Plane)-z‖ ≤ B*(x 0+x 1+4*H) at hnorm
  have hs : s < a+d := by
    have hlt : B*(B*F*s+2*H) < B*(B*F*(a+d)+2*H) :=
      hw.trans_le (hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) hB0.le))
    have hlt' : B*F*s+2*H < B*F*(a+d)+2*H := by nlinarith only [hlt,hB0]
    have hp := mul_pos hB0 hF0
    nlinarith only [hlt',hp]
  let shift : Plane := (thinScale g E*(H/F)) • (fun i => g.directions i 0) +
    (thinScale g E*(F*H)) • (fun i => g.directions i 1)
  let v : Plane := (ψ w : Plane)-ψ z
  let e : Plane := v-(a • (fun i => g.directions i 0)+d • (fun i => g.directions i 1))
  have hshift := direction_offset_bound g (thinScale_pos g hE).le (hbound E hE).2.1 hH hF0
  have heq : a • (fun i => g.directions i 0)+d • (fun i => g.directions i 1) =
      matrixMap (thinMatrix g E F) ((w : Plane)-z)+shift := by
    rw [thinMatrix_apply]
    ext i
    dsimp [a,d,x,shift]
    ring
  have hv : ‖v-matrixMap (thinMatrix g E F) ((w : Plane)-z)‖ ≤ 2*b := by
    have hid : v-matrixMap (thinMatrix g E F) ((w : Plane)-z) =
        ((ψ w : Plane)-matrixMap (thinMatrix g E F) w)-
          ((ψ z : Plane)-matrixMap (thinMatrix g E F) z) := by
      change ((ψ w : Plane)-ψ z)-matrixMap (thinMatrix g E F) ((w : Plane)-z) = _
      rw [map_sub]
      abel
    rw [hid]
    exact (norm_sub_le _ _).trans (by linarith [hψ z,hψ w])
  have he : ‖e‖ ≤ err := by
    have hid : e = (v-matrixMap (thinMatrix g E F) ((w : Plane)-z))-shift := by
      change v-(a • (fun i => g.directions i 0)+d • (fun i => g.directions i 1)) = _
      rw [heq]
      abel
    rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add hv hshift)
  have hm : ‖e‖+r₀+1 ≤ ρ*(a+d) := by
    have hlt : err+r₀+1 < ρ*(a+d) := by
      have ht := (div_lt_iff₀ hρ).1 hs
      simpa only [mul_comm] using ht
    linarith
  have hc := cone_margin_with_gaps g.cone g.quadrant _ _ ρ hmargin ha0 hd0
    (hs0.trans hs) hr₀ e hm
  have hid : a • (fun i => g.directions i 0)+d • (fun i => g.directions i 1)+e = v := by
    change _ + (v-_) = v
    abel
  rw [hid] at hc
  exact hc

end AhlbergHoffman.Strict.R415.P4
