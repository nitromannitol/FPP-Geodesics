/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.Statements.ContactArc
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotated orthonormal frames

Explicit coordinate rotations used to put a compact contact set into a quadrant.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

def frameLinear (a b : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[a * x 0 + b * x 1, -b * x 0 + a * x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

def frameLinearEquiv (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    Plane ≃ₗ[ℝ] Plane where
  toFun := frameLinear a b
  invFun x := !₂[a * x 0 - b * x 1, b * x 0 + a * x 1]
  left_inv x := by
    ext i
    fin_cases i
    · change a * (a * x 0 + b * x 1) - b * (-b * x 0 + a * x 1) = x 0
      calc
        _ = (a ^ 2 + b ^ 2) * x 0 := by ring
        _ = x 0 := by rw [hab]; ring
    · change b * (a * x 0 + b * x 1) + a * (-b * x 0 + a * x 1) = x 1
      calc
        _ = (a ^ 2 + b ^ 2) * x 1 := by ring
        _ = x 1 := by rw [hab]; ring
  right_inv x := by
    ext i
    fin_cases i
    · change a * (a * x 0 - b * x 1) + b * (b * x 0 + a * x 1) = x 0
      calc
        _ = (a ^ 2 + b ^ 2) * x 0 := by ring
        _ = x 0 := by rw [hab]; ring
    · change -b * (a * x 0 - b * x 1) + a * (b * x 0 + a * x 1) = x 1
      calc
        _ = (a ^ 2 + b ^ 2) * x 1 := by ring
        _ = x 1 := by rw [hab]; ring
  map_add' x y := (frameLinear a b).map_add x y
  map_smul' c x := (frameLinear a b).map_smul c x

/-- The positive coordinate rotation with matrix `[[a,b],[-b,a]]`. -/
def frameRotation (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.mk (frameLinearEquiv a b hab) (by
    intro x
    have hs : ‖frameLinearEquiv a b hab x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [frameLinearEquiv, frameLinear]
      calc
        (a * x 0 + b * x 1) ^ 2 + (-b * x 0 + a * x 1) ^ 2 =
            (a ^ 2 + b ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
        _ = (x 0) ^ 2 + (x 1) ^ 2 := by rw [hab]; ring
    have hA := norm_nonneg (frameLinearEquiv a b hab x)
    have hx := norm_nonneg x
    nlinarith only [hs, hA, hx,
      sq_nonneg (‖frameLinearEquiv a b hab x‖ - ‖x‖)])

@[simp] theorem frameRotation_apply (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (x : Plane) :
    frameRotation a b hab x = !₂[a * x 0 + b * x 1, -b * x 0 + a * x 1] := rfl

theorem frameRotation_det (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    LinearMap.det (frameRotation a b hab).toLinearMap = 1 := by
  let bfun : Module.Basis (Fin 2) ℝ Plane := PiLp.basisFun 2 ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix bfun]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, bfun, frameRotation, frameLinearEquiv, frameLinear]
  nlinarith only [hab]

theorem frameRotation_commute_planeRot (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (x : Plane) :
    frameRotation a b hab (planeRot x) = planeRot (frameRotation a b hab x) := by
  ext i
  fin_cases i
  all_goals simp [frameRotation, frameLinearEquiv, frameLinear, planeRot]
  all_goals ring

end AhlbergHoffman.A2.PartB.Late
