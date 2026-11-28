/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinMap
import Mathlib.Tactic

/-! # Uniform bounds for the compressed thin box -/

@[expose] public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.P4

/-- A convenient fixed bound for the two target directions. -/
def directionBound (g : ThinGeometryData) : ℝ :=
  max 1 (‖(fun i => g.directions i 0 : Plane)‖ + ‖(fun i => g.directions i 1 : Plane)‖)

theorem directionBound_pos (g : ThinGeometryData) : 0 < directionBound g :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem norm_direction_combination (g : ThinGeometryData) (a b : ℝ) :
    ‖a • (fun i => g.directions i 0) + b • (fun i => g.directions i 1)‖ ≤
      directionBound g * (|a|+|b|) := by
  have hu : ‖(fun i => g.directions i 0 : Plane)‖ ≤ directionBound g :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_right _ _)
  have hv : ‖(fun i => g.directions i 1 : Plane)‖ ≤ directionBound g :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _)
  calc _ ≤ ‖a • (fun i => g.directions i 0 : Plane)‖ +
      ‖b • (fun i => g.directions i 1 : Plane)‖ := norm_add_le _ _
    _ = |a| *‖(fun i => g.directions i 0 : Plane)‖ +
      |b| *‖(fun i => g.directions i 1 : Plane)‖ := by rw [norm_smul, norm_smul]; rfl
    _ ≤ |a| *directionBound g + |b| *directionBound g :=
      add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ = _ := by ring

theorem thin_norm_le (g : ThinGeometryData) {E : PlaneMatrix} (hE : E ∈ g.matrices)
    {B : ℝ} (hB : thinScale g E ≤ B) {F : ℝ} (hF : 0 < F) (z : Plane) :
    ‖matrixMap (thinMatrix g E F) z‖ ≤
      B*directionBound g*(|(E⁻¹ *ᵥ z) 0|/F + F*|(E⁻¹ *ᵥ z) 1|) := by
  rw [thinMatrix_apply]
  have ha := thinScale_pos g hE
  have h := norm_direction_combination g
    (thinScale g E*((E⁻¹ *ᵥ z) 0/F)) (thinScale g E*(F*(E⁻¹ *ᵥ z) 1))
  have heq : directionBound g *
      (|thinScale g E*((E⁻¹ *ᵥ z) 0/F)| + |thinScale g E*(F*(E⁻¹ *ᵥ z) 1)|) =
      thinScale g E*directionBound g*(|(E⁻¹ *ᵥ z) 0|/F + F*|(E⁻¹ *ᵥ z) 1|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos ha, abs_of_pos hF]
    ring
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (directionBound_pos g).le) (by positivity))

/-- For each fixed compression parameter, the transformed operator norms
are uniformly bounded over the compact family of source matrices. -/
theorem thin_operator_bound (g : ThinGeometryData) (F : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ E ∈ g.matrices, ‖matrixMap (thinMatrix g E F)‖ ≤ M := by
  have hscale : Continuous (thinScale g) := by
    unfold thinScale
    exact Real.continuous_sqrt.comp (continuous_id.matrix_det.div_const _)
  have hinv : ContinuousOn (fun E : PlaneMatrix => E⁻¹) g.matrices := by
    intro E hE
    apply (continuousAt_matrix_inv E ?_).continuousWithinAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (g.matrix_det_pos E hE).ne'
  have haux : Continuous (fun p : ℝ × PlaneMatrix =>
      p.1 • (g.directions * diagonal ![F⁻¹,F] * p.2)) := by fun_prop
  have hm : ContinuousOn (fun E => matrixMap (thinMatrix g E F)) g.matrices := by
    apply continuous_matrixMap.comp_continuousOn
    exact haux.comp_continuousOn (hscale.continuousOn.prodMk hinv)
  obtain ⟨M,hM⟩ := g.compact_matrices.exists_bound_of_continuousOn hm
  exact ⟨max M 0, le_max_right _ _, fun E hE => (hM E hE).trans (le_max_left _ _)⟩

/-- The inverse coordinates invert the matrix: `E (E⁻¹ z) = z`. -/
theorem matrix_inverse_coordinates {E : PlaneMatrix} (hE : E.det ≠ 0) (z : Plane) :
    matrixMap E (E⁻¹ *ᵥ z) = z := by
  rw [matrixMap_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE),
    Matrix.one_mulVec]

end AhlbergHoffman.Strict.R415.P4
