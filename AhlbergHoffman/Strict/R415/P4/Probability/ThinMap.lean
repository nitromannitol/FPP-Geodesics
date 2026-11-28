/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ConeMargin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # Determinant-one compression of a planar thin box

The data are the deterministic cone, its two interior directions, and a
compact family of positively oriented coordinate matrices. No estimate is
included in the data.
-/

@[expose] public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.P4

abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- A planar matrix acting as a continuous linear map. -/
def matrixMap (E : PlaneMatrix) : Plane →L[ℝ] Plane :=
  (Matrix.toLin' E).toContinuousLinearMap

@[simp] theorem matrixMap_apply (E : PlaneMatrix) (x : Plane) :
    matrixMap E x = E *ᵥ x := rfl

theorem continuous_matrixMap : Continuous (matrixMap : PlaneMatrix → Plane →L[ℝ] Plane) :=
  ((LinearMap.toContinuousLinearMap : (Plane →ₗ[ℝ] Plane) ≃ₗ[ℝ] _).toLinearMap.comp
    (Matrix.toLin' : PlaneMatrix ≃ₗ[ℝ] _).toLinearMap).continuous_of_finiteDimensional

/-- Data for the thin geometry. Containment of the cone in the nonnegative quadrant
suffices; strict containment is not needed. -/
structure ThinGeometryData where
  cone : ProperCone ℝ Plane
  quadrant : ∀ x ∈ cone, ∀ i, 0 ≤ x i
  directions : PlaneMatrix
  interior_column : ∀ j, (fun i => directions i j) ∈ interior (cone : Set Plane)
  directions_det_pos : 0 < directions.det
  matrices : Set PlaneMatrix
  compact_matrices : IsCompact matrices
  matrix_det_pos : ∀ E ∈ matrices, 0 < E.det

/-- The positive determinant normalization. -/
def thinScale (g : ThinGeometryData) (E : PlaneMatrix) : ℝ :=
  Real.sqrt (E.det/g.directions.det)

/-- The thin matrix `thinScale g E • (g.directions * diagonal ![F⁻¹, F] * E⁻¹)`, including its scalar prefactor. -/
def thinMatrix (g : ThinGeometryData) (E : PlaneMatrix) (F : ℝ) : PlaneMatrix :=
  thinScale g E • (g.directions * diagonal ![F⁻¹,F] * E⁻¹)

theorem thinScale_pos (g : ThinGeometryData) {E : PlaneMatrix} (hE : E ∈ g.matrices) :
    0 < thinScale g E := Real.sqrt_pos.2 (div_pos (g.matrix_det_pos E hE) g.directions_det_pos)

theorem thinMatrix_det (g : ThinGeometryData) {E : PlaneMatrix} (hE : E ∈ g.matrices)
    {F : ℝ} (hF : 0 < F) : (thinMatrix g E F).det = 1 := by
  have hE0 := (g.matrix_det_pos E hE).ne'
  have hU0 := g.directions_det_pos.ne'
  have ha := Real.sq_sqrt (le_of_lt (div_pos (g.matrix_det_pos E hE) g.directions_det_pos))
  simp only [thinMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [inv_mul_cancel₀ hF.ne', mul_one]
  dsimp [thinScale]
  rw [ha]
  field_simp

/-- The compression written in the original matrix coordinates. -/
theorem thinMatrix_apply (g : ThinGeometryData) (E : PlaneMatrix) (F : ℝ) (z : Plane) :
    matrixMap (thinMatrix g E F) z =
      (thinScale g E * ((E⁻¹ *ᵥ z) 0 / F)) • (fun i => g.directions i 0) +
      (thinScale g E * (F * (E⁻¹ *ᵥ z) 1)) • (fun i => g.directions i 1) := by
  simp only [matrixMap_apply, thinMatrix, Matrix.smul_mulVec]
  ext i
  simp [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal, dotProduct,
    Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-- Compactness bounds the matrix, its inverse, and both positive scalar
normalizations uniformly over the allowed deterministic matrices. -/
theorem thin_compact_bounds (g : ThinGeometryData) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ E ∈ g.matrices,
      ‖matrixMap E‖ ≤ B ∧ ‖matrixMap E⁻¹‖ ≤ B ∧
      thinScale g E ≤ B ∧ (thinScale g E)⁻¹ ≤ B := by
  have hscale : Continuous (thinScale g) := by
    unfold thinScale
    exact Real.continuous_sqrt.comp (continuous_id.matrix_det.div_const _)
  have hinv : ContinuousOn (fun E : PlaneMatrix => E⁻¹) g.matrices := by
    intro E hE
    apply (continuousAt_matrix_inv E ?_).continuousWithinAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (g.matrix_det_pos E hE).ne'
  let f : PlaneMatrix → ℝ := fun E => ‖matrixMap E‖ + ‖matrixMap E⁻¹‖ +
    thinScale g E + (thinScale g E)⁻¹
  have hf : ContinuousOn f g.matrices := by
    apply (((continuous_matrixMap.norm.continuousOn).add
      (continuous_matrixMap.continuousOn.comp hinv (fun _ _ => mem_univ _)).norm).add
      hscale.continuousOn).add
    exact hscale.continuousOn.inv₀ (fun E hE => (thinScale_pos g hE).ne')
  obtain ⟨M, hM⟩ := g.compact_matrices.exists_bound_of_continuousOn hf
  refine ⟨max 1 M, le_max_left _ _, fun E hE => ?_⟩
  have ha := thinScale_pos g hE
  have hi := inv_pos.2 ha
  have hm := (le_abs_self (f E)).trans (hM E hE)
  dsimp [f] at hm
  have hB := le_max_right (1 : ℝ) M
  have hn := norm_nonneg (matrixMap E)
  have hn' := norm_nonneg (matrixMap E⁻¹)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end AhlbergHoffman.Strict.R415.P4
