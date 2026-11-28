/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.Statements.ToPlane
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A rotation of the plane is complex multiplication

A linear isometry of the plane of determinant one has matrix `[[a, -c], [c, a]]`, `a ^ 2 + c ^ 2 = 1`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

/-- The complex number of a plane vector. -/
noncomputable def toC (x : Plane) : ℂ := ⟨x 0, x 1⟩

theorem rotation_coords (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    (x : Plane) :
    (A x) 0 = (A (EuclideanSpace.single 0 1)) 0 * x 0 - (A (EuclideanSpace.single 0 1)) 1 * x 1 ∧
    (A x) 1 = (A (EuclideanSpace.single 0 1)) 1 * x 0 + (A (EuclideanSpace.single 0 1)) 0 * x 1 := by
  set e0 : Plane := EuclideanSpace.single 0 1 with he0
  set e1 : Plane := EuclideanSpace.single 1 1 with he1
  set a := (A e0) 0 with ha
  set c := (A e0) 1 with hc
  set b := (A e1) 0 with hb
  set d := (A e1) 1 with hd
  have hn0 : a ^ 2 + c ^ 2 = 1 := by
    have h := A.norm_map e0
    have h1 : ‖e0‖ = 1 := by simp [he0]
    rw [h1] at h
    have := congrArg (fun t => t ^ 2) h
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at this
    simpa [ha, hc] using this
  have hn1 : b ^ 2 + d ^ 2 = 1 := by
    have h := A.norm_map e1
    have h1 : ‖e1‖ = 1 := by simp [he1]
    rw [h1] at h
    have := congrArg (fun t => t ^ 2) h
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at this
    simpa [hb, hd] using this
  have hdt : a * d - b * c = 1 := by
    let bfun : Module.Basis (Fin 2) ℝ Plane := PiLp.basisFun 2 ℝ (Fin 2)
    have h := hdet
    rw [← LinearMap.det_toMatrix bfun, Matrix.det_fin_two] at h
    simpa [LinearMap.toMatrix_apply, bfun, ha, hb, hc, hd, he0, he1, mul_comm] using h
  have hsq : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by linear_combination hn0 + hn1 - 2 * hdt
  have hq1 : (a - d) ^ 2 = 0 := by
    linarith only [hsq, sq_nonneg (a - d), sq_nonneg (b + c)]
  have hq2 : (b + c) ^ 2 = 0 := by
    linarith only [hsq, sq_nonneg (a - d), sq_nonneg (b + c)]
  have hdd : d = a := by linarith only [(pow_eq_zero_iff two_ne_zero).mp hq1]
  have hbc : b = -c := by linarith only [(pow_eq_zero_iff two_ne_zero).mp hq2]
  have hx : x = x 0 • e0 + x 1 • e1 := by
    ext i; fin_cases i <;> simp [he0, he1]
  have hAx : A x = x 0 • A e0 + x 1 • A e1 := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  rw [hAx]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← ha, ← hc, ← hb, ← hd, hdd, hbc]
  constructor <;> ring

end AhlbergHoffman.A2.PartB.Late
