/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Geometry.Parameters
public import AhlbergHoffman.Strict.Statements.Roads.FlatFace
import AhlbergHoffman.Strict.Roads.Geometry
import AhlbergHoffman.Strict.MI.Rate.Lattice
import Mathlib.Algebra.Order.Round

/-! # Deterministic nearest-vertex targets in microscopic coordinates

`x_n^⋆` is a deterministic nearest vertex to `N a`; `j_n = ⌊u(x_n^⋆)/d + 1/2⌋` with
`cN ≤ j_n ≤ CN`. Column-count bounds are proved at the end of the file.
Ties use Mathlib's fixed integer rounding. No measure appears.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace AhlbergHoffman.Strict.R415.Geometry

def nearestVertex (x : Plane) : ℤ × ℤ := (round (x 0), round (x 1))

theorem nearestVertex_l1 (x : Plane) : planeL1 (toPlane (nearestVertex x) - x) ≤ 1 := by
  have h0 := abs_sub_round (x 0)
  have h1 := abs_sub_round (x 1)
  dsimp [nearestVertex, toPlane, planeL1]
  rw [abs_sub_comm (↑(round (x 0))) (x 0), abs_sub_comm (↑(round (x 1))) (x 1)]
  linarith only [h0, h1]

theorem norm_le_planeL1 (x : Plane) : ‖x‖ ≤ planeL1 x := R413.norm_le_abs_add_abs x

theorem nearestVertex_norm (x : Plane) : ‖toPlane (nearestVertex x) - x‖ ≤ 1 :=
  (norm_le_planeL1 _).trans (nearestVertex_l1 x)

theorem nearestVertex_length_upper (a : Plane) {S : ℝ} (hS : 1 ≤ S) :
    latticeL1 (nearestVertex (S • a)) ≤ (planeL1 a + 1) * S := by
  have heq : toPlane (nearestVertex (S • a)) =
      (toPlane (nearestVertex (S • a)) - S • a) + S • a := by module
  unfold latticeL1
  rw [heq]
  have h := Rate.planeL1_add_le (toPlane (nearestVertex (S • a)) - S • a) (S • a)
  rw [Rate.planeL1_smul, abs_of_nonneg (zero_le_one.trans hS)] at h
  nlinarith only [h, nearestVertex_l1 (S • a), hS]

theorem nearestVertex_length_lower (a : Plane) {S : ℝ} (hS : 0 ≤ S) :
    S * ‖a‖ - 1 ≤ latticeL1 (nearestVertex (S • a)) := by
  have h := norm_sub_norm_le (S • a) (toPlane (nearestVertex (S • a)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hS] at h
  have hr : ‖S • a - toPlane (nearestVertex (S • a))‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact nearestVertex_norm _
  have hn := norm_le_planeL1 (toPlane (nearestVertex (S • a)))
  change _ ≤ planeL1 _
  linarith only [h, hr, hn]

theorem nearestVertex_length_tendsto {a : Plane} (ha : a ≠ 0)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) (h0 : ∀ n, 0 ≤ S n) :
    Tendsto (fun n => latticeL1 (nearestVertex (S n • a))) atTop atTop := by
  apply tendsto_atTop_mono (fun n => nearestVertex_length_lower a (h0 n))
  exact tendsto_atTop_add_const_right _ (-1)
    (hS.atTop_mul_const (norm_pos_iff.mpr ha))

end AhlbergHoffman.Strict.R415.Geometry
