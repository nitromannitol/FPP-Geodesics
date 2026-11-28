/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Geometry.RoadMeeting
import Mathlib.Tactic.Module

/-! # Tracking in an arbitrary frame and at microscopic scale

Deterministic offsets only
change the finite global tracking constant used to find an intersection.
-/

public section

namespace AhlbergHoffman.Strict.R415.P1

theorem norm_tracking_of_frame_tracking (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) (hn : 0 < n) (x a : Plane) (r : ℝ)
    (hR : ∀ v : ℝ, ‖frame ((1 / n) • walkPoint R v - (x + R.1.2 v • a))‖ ≤ r) :
    ∀ v : ℝ, ‖walkPoint R v - R.1.2 v • (n • a)‖ ≤
      n * (‖x‖ + ‖frame.symm.toContinuousLinearMap‖ * r) := by
  intro v
  let e := (1 / n) • walkPoint R v - (x + R.1.2 v • a)
  have he : ‖e‖ ≤ ‖frame.symm.toContinuousLinearMap‖ * r := by
    calc ‖e‖ = ‖frame.symm (frame e)‖ := by rw [frame.symm_apply_apply]
      _ ≤ ‖frame.symm.toContinuousLinearMap‖ * ‖frame e‖ :=
        frame.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖frame.symm.toContinuousLinearMap‖ * r :=
        mul_le_mul_of_nonneg_left (hR v) (norm_nonneg _)
  have hrepr : walkPoint R v - R.1.2 v • (n • a) = n • (x + e) := by
    dsimp only [e]
    simp only [smul_add, smul_sub, smul_smul, mul_one_div_cancel hn.ne', one_smul]
    module
  rw [hrepr, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_left ((norm_add_le x e).trans (add_le_add le_rfl he)) hn.le

/-- This has the scaled tracking premise used by the road class, with arbitrary origins. -/
theorem roads_meet_of_frame_tracking (R S : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) (hn : 0 < n)
    (x y a b : Plane) (r s : ℝ) (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0)
    (hR : ∀ v : ℝ, ‖frame ((1 / n) • walkPoint R v - (x + R.1.2 v • a))‖ ≤ r)
    (hS : ∀ v : ℝ, ‖frame ((1 / n) • walkPoint S v - (y + S.1.2 v • b))‖ ≤ s) :
    ∃ i j : ℤ, R.1.1 i = S.1.1 j := by
  have hdet' : (n • a) 0 * (n • b) 1 - (n • a) 1 * (n • b) 0 ≠ 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show n * a 0 * (n * b 1) - n * a 1 * (n * b 0) =
      n ^ 2 * (a 0 * b 1 - a 1 * b 0) by ring]
    exact mul_ne_zero (pow_ne_zero _ hn.ne') hdet
  exact roads_meet_of_norm_tracking R S (n • a) (n • b) _ _ hdet'
    (norm_tracking_of_frame_tracking R frame n hn x a r hR)
    (norm_tracking_of_frame_tracking S frame n hn y b s hS)

end AhlbergHoffman.Strict.R415.P1
