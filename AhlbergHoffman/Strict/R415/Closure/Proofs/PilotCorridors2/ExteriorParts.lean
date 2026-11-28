/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Calibration.BoxPotential
public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessNetwork
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.CorridorGrid
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourCoordinates
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability and a.s. bounds at the exterior and portal vertices

The clock-distance exterior parameter is measurable. On the tracking event its clock is within
`1` of its cut level, and its vertex and the portals have cell coordinates within a deterministic
bound. Through the inverse source frame, these vertices then lie in a fixed finite vertex box.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- A lattice point whose cell coordinates are bounded lies in a fixed vertex box. -/
theorem mem_vertexBox_of_cellCoord (I : Run P p S) (o : Fin 2) (v : ℤ × ℤ) {C : ℝ}
    (h0 : |cellCoord I o v 0| ≤ C) (h1 : |cellCoord I o v 1| ≤ C) :
    v ∈ Calibration.vertexBox
      ⌈(I.n : ℝ) * ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * C⌉₊ := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hC : 0 ≤ C := (abs_nonneg _).trans h0
  have hv : toPlane v = (I.n : ℝ) • (sourceFrame I o).symm (cellCoord I o v) := by
    unfold cellCoord
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_smul, mul_one_div_cancel hn.ne', one_smul]
  have hnorm : ‖cellCoord I o v‖ ≤ C := by
    refine (pi_norm_le_iff_of_nonneg hC).2 fun k => ?_
    rw [Real.norm_eq_abs]
    rcases fin_two_cases k with rfl | rfl
    · exact h0
    · exact h1
  apply Roads.mem_vertexBox_of_norm_le
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
  have hop := ((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm (cellCoord I o v)
  have hop' : ‖(sourceFrame I o).symm (cellCoord I o v)‖ ≤
      ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖cellCoord I o v‖ := hop
  have hS : 0 ≤ ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ := norm_nonneg _
  calc (I.n : ℝ) * ‖(sourceFrame I o).symm (cellCoord I o v)‖
      ≤ (I.n : ℝ) * (‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * C) := by
        gcongr
        exact hop'.trans (mul_le_mul_of_nonneg_left hnorm hS)
    _ = (I.n : ℝ) * ‖((sourceFrame I o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * C := by ring
    _ ≤ _ := Nat.le_ceil _

theorem abs_wallFraction_le (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) : |wallFraction I o π j| ≤ 1 := by
  unfold wallFraction
  have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  rw [abs_of_nonneg (by positivity), div_le_one hm]
  exact_mod_cast (Recipes.Integrator.Envelope.fixedPhase I
    (Gauges.wallCopy I (RealizedAccess.world o) j) π).isLt.le

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
