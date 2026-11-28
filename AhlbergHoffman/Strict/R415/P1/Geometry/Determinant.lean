/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ToPlane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Nonparallel directions in an arbitrary frame

Determinants are expressed
in physical coordinates to match the finite lattice adapters.
-/

public section

namespace AhlbergHoffman.Strict.R415.P1

theorem determinant_ne_zero_of_frame (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (a b : Plane)
    (hframe : frame a 0 * frame b 1 - frame a 1 * frame b 0 ≠ 0) :
    a 0 * b 1 - a 1 * b 0 ≠ 0 := by
  have hrepr (v : Plane) : v = v 0 • toPlane (1, 0) + v 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hlinear (v : Plane) (i : Fin 2) : frame v i =
      v 0 * frame (toPlane (1, 0)) i + v 1 * frame (toPlane (0, 1)) i := by
    simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun w : Plane => frame w i) (hrepr v)
  intro hphys
  apply hframe
  calc frame a 0 * frame b 1 - frame a 1 * frame b 0 =
      (frame (toPlane (1, 0)) 0 * frame (toPlane (0, 1)) 1 -
        frame (toPlane (1, 0)) 1 * frame (toPlane (0, 1)) 0) *
          (a 0 * b 1 - a 1 * b 0) := by
            rw [hlinear a 0, hlinear b 1, hlinear a 1, hlinear b 0]
            ring
    _ = 0 := by rw [hphys, mul_zero]

theorem frame_axes_determinant_ne_zero (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) :
    (frame.symm (Pi.single 0 1)) 0 * (frame.symm (Pi.single 1 1)) 1 -
      (frame.symm (Pi.single 0 1)) 1 * (frame.symm (Pi.single 1 1)) 0 ≠ 0 := by
  apply determinant_ne_zero_of_frame frame
  simp only [frame.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, sub_zero, ne_eq,
    one_ne_zero, not_false_eq_true]

end AhlbergHoffman.Strict.R415.P1
