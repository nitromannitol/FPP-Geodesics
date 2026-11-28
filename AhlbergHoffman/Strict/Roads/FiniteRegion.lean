/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WalkBounds
public import AhlbergHoffman.Strict.Roads.RestrictedCost

/-! # Finite oblique balls and confined coordinate paths

The deterministic vertex set is
the closed ball in the sup norm of the frame.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem finite_oblique_ball (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (a : ℤ × ℤ) (R : ℝ) :
    {x : ℤ × ℤ | ‖frame (toPlane x - toPlane a)‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖toPlane a‖ + ‖frame.symm.toContinuousLinearMap‖ * |R|)
  apply (Calibration.vertexBox N).finite_toSet.subset
  intro x hx
  apply mem_vertexBox_of_norm_le
  calc
    ‖toPlane x‖ = ‖(toPlane x - toPlane a) + toPlane a‖ := by rw [sub_add_cancel]
    _ ≤ ‖toPlane x - toPlane a‖ + ‖toPlane a‖ := norm_add_le _ _
    _ ≤ ‖frame.symm.toContinuousLinearMap‖ * |R| + ‖toPlane a‖ := by
      apply add_le_add ?_ le_rfl
      calc
        _ = ‖frame.symm (frame (toPlane x - toPlane a))‖ := by rw [frame.symm_apply_apply]
        _ ≤ ‖frame.symm.toContinuousLinearMap‖ * ‖frame (toPlane x - toPlane a)‖ :=
          frame.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (norm_nonneg _)
    _ ≤ N := by linarith only [hN]

def obliqueBall (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (a : ℤ × ℤ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (finite_oblique_ball frame a R).toFinset

theorem mem_obliqueBall (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (a x : ℤ × ℤ) (R : ℝ) :
    x ∈ obliqueBall frame a R ↔ ‖frame (toPlane x - toPlane a)‖ ≤ R :=
  (finite_oblique_ball frame a R).mem_toFinset

theorem detour_confined (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {u v x y : ℤ × ℤ} (path : grid.Walk u v) (hx : x ∈ path.support)
    (detour : grid.Walk x y) (hlen : detour.length ≤ 9) {R : ℝ}
    (hR : ‖frame.toContinuousLinearMap‖ * (path.length + 9) ≤ R) :
    ∀ z ∈ detour.support, z ∈ obliqueBall frame u R := by
  intro z hz
  exact (mem_obliqueBall frame u z R).2 ((short_detour_tracking frame path hx detour hlen hz).trans hR)

end AhlbergHoffman.Strict.Roads
