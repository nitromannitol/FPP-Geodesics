/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinMatching
import Mathlib.Tactic

/-! # The uniform size of a compressed thin parallelogram -/

@[expose] public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.P4

/-- Membership in the thin parallelogram, in the inverse coordinates `E⁻¹ z`. -/
def InThinBox (E : PlaneMatrix) (H c N δ : ℝ) (z : Plane) : Prop :=
  -H ≤ (E⁻¹ *ᵥ z) 0 ∧ (E⁻¹ *ᵥ z) 0 ≤ c*N+H ∧
  -H ≤ (E⁻¹ *ᵥ z) 1 ∧ (E⁻¹ *ᵥ z) 1 ≤ δ*N+H

theorem thin_box_norm_le (g : ThinGeometryData) {E : PlaneMatrix} (hE : E ∈ g.matrices)
    {B H c N δ F : ℝ} (hB : thinScale g E ≤ B) (hB0 : 0 ≤ B)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hF : 0 < F)
    (z : Plane) (hz : InThinBox E H c N δ z) :
    ‖matrixMap (thinMatrix g E F) z‖ ≤
      (B*directionBound g*(c+1))*(N/F+F*δ*N) +
        B*directionBound g*H*(F⁻¹+F) := by
  have hx : |(E⁻¹ *ᵥ z) 0| ≤ c*N+H := abs_le.2 ⟨by nlinarith [hz.1], hz.2.1⟩
  have hy : |(E⁻¹ *ᵥ z) 1| ≤ δ*N+H := abs_le.2 ⟨by nlinarith [hz.2.2.1], hz.2.2.2⟩
  have hcost : |(E⁻¹ *ᵥ z) 0|/F+F*|(E⁻¹ *ᵥ z) 1| ≤
      (c*N+H)/F+F*(δ*N+H) := add_le_add (div_le_div_of_nonneg_right hx hF.le)
        (mul_le_mul_of_nonneg_left hy hF.le)
  have hs : c*(N/F)+F*δ*N ≤ (c+1)*(N/F+F*δ*N) := by
    have h1 : 0 ≤ N/F := div_nonneg hN hF.le
    have h2 : 0 ≤ F*δ*N := mul_nonneg (mul_nonneg hF.le hδ) hN
    nlinarith
  calc _ ≤ B*directionBound g*(|(E⁻¹ *ᵥ z) 0|/F+F*|(E⁻¹ *ᵥ z) 1|) :=
      thin_norm_le g hE hB hF z
    _ ≤ B*directionBound g*((c*N+H)/F+F*(δ*N+H)) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hB0 (directionBound_pos g).le)
    _ = B*directionBound g*(c*(N/F)+F*δ*N) +
      B*directionBound g*H*(F⁻¹+F) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hB0 (directionBound_pos g).le)
      nlinarith only [hh]

/-- A norm bound on inverse coordinates, using the all-pairs order error. -/
theorem ordered_inverse_norm_le {E : PlaneMatrix} (hE : E.det ≠ 0)
    {B H : ℝ} (hB : ‖matrixMap E‖ ≤ B) (hB0 : 0 ≤ B) (hH : 0 ≤ H)
    (z : Plane) (hz : ∀ i, -H ≤ (E⁻¹ *ᵥ z) i) :
    ‖z‖ ≤ B*((E⁻¹ *ᵥ z) 0+(E⁻¹ *ᵥ z) 1+4*H) := by
  have hx : ‖E⁻¹ *ᵥ z‖ ≤ (E⁻¹ *ᵥ z) 0+(E⁻¹ *ᵥ z) 1+4*H := by
    apply (pi_norm_le_iff_of_nonneg (by linarith [hz 0,hz 1])).2
    intro i
    fin_cases i
    · change |(E⁻¹ *ᵥ z) 0| ≤ (E⁻¹ *ᵥ z) 0+(E⁻¹ *ᵥ z) 1+4*H
      exact abs_le.2 ⟨by linarith [hz 0,hz 1], by linarith [hz 1]⟩
    · change |(E⁻¹ *ᵥ z) 1| ≤ (E⁻¹ *ᵥ z) 0+(E⁻¹ *ᵥ z) 1+4*H
      exact abs_le.2 ⟨by linarith [hz 0,hz 1], by linarith [hz 0]⟩
  calc ‖z‖ = ‖matrixMap E (E⁻¹ *ᵥ z)‖ := by rw [matrix_inverse_coordinates hE]
    _ ≤ ‖matrixMap E‖*‖E⁻¹ *ᵥ z‖ := (matrixMap E).le_opNorm _
    _ ≤ _ := mul_le_mul hB hx (norm_nonneg _) hB0

/-- Elementary lower bound on the sum of the two compressed nonnegative
coefficients. It is uniform in the allowed matrix. -/
theorem compression_coefficient_sum {a B F x y : ℝ} (ha : 0 < a) (hB : a⁻¹ ≤ B)
    (hF : 1 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x+y ≤ B*F*(a*(x/F)+a*(F*y)) := by
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have hBa : 1 ≤ B*a := by
    have := mul_le_mul_of_nonneg_right hB ha.le
    simpa only [inv_mul_cancel₀ ha.ne'] using this
  have h1 : x ≤ B*a*x := by nlinarith
  have h2 : y ≤ B*a*(F^2*y) := by
    have hFF : 1 ≤ F^2 := by nlinarith
    have hFy : y ≤ F^2*y := by nlinarith
    exact hFy.trans (by nlinarith [mul_nonneg (sub_nonneg.2 hBa) (mul_nonneg (sq_nonneg F) hy)])
  calc x+y ≤ B*a*x+B*a*(F^2*y) := add_le_add h1 h2
    _ = _ := by field_simp

end AhlbergHoffman.Strict.R415.P4
