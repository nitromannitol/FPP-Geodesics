/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.LowerGeometry

/-! # Bounded crossing corners for the two road directions

Global intersection is supplied by
the finite planarity statement, and the exact inverse coordinates put
that intersection in bounded nominal windows.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem roadCoord_error_le (g : RoadGeometry f) {x y : Plane} {r : ℝ}
    (hxy : ‖g.frame (x - y)‖ ≤ r) :
    |roadCoordA g x - roadCoordA g y| ≤ (4 / 3) * r ∧
      |roadCoordB g x - roadCoordB g y| ≤ (4 / 3) * r := by
  constructor
  · rw [← map_sub]
    exact (abs_roadCoordA_le g _).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  · rw [← map_sub]
    exact (abs_roadCoordB_le g _).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))

theorem exists_cornerMeeting (g : RoadGeometry f) (R S : ParametrizedWalk)
    {n r : ℝ} (hn : 0 < n) (col row : ℝ)
    (hR : ∀ u : ℝ, ‖g.frame ((1 / n) • walkPoint R u -
      (row • directionB g + R.1.2 u • directionA g))‖ ≤ r)
    (hS : ∀ u : ℝ, ‖g.frame ((1 / n) • walkPoint S u -
      (col • directionA g + S.1.2 u • directionB g))‖ ≤ r) :
    ∃ i j : ℤ, R415.P1.windowMeeting (col - 4 * r) (col + 4 * r)
      (row - 4 * r) (row + 4 * r) (R, S) i j := by
  obtain ⟨i, j, hij⟩ := R415.P1.roads_meet_of_frame_tracking R S g.frame n hn
    (row • directionB g) (col • directionA g) (directionA g) (directionB g) r r
    (determinant_directions_ne_zero g) hR hS
  have he : walkPoint R i = walkPoint S j := by
    rw [R415.P1.walkPoint_int, R415.P1.walkPoint_int, hij]
  have hri := roadCoord_error_le g (hR i)
  have hsj := roadCoord_error_le g (hS j)
  simp only [map_add, map_smul, roadCoordA_directionA, roadCoordA_directionB,
    roadCoordB_directionA, roadCoordB_directionB, smul_eq_mul, mul_zero, mul_one,
    zero_add, add_zero] at hri hsj
  rw [← he] at hsj
  have hr : 0 ≤ r := (norm_nonneg _).trans (hR i)
  have hi : |R.1.2 i - col| ≤ 4 * r := by
    have hh := (abs_sub_le (R.1.2 i) (roadCoordA g ((1 / n) • walkPoint R i)) col).trans
      (add_le_add (by simpa only [map_smul, smul_eq_mul, abs_sub_comm] using hri.1)
        (by simpa only [map_smul, smul_eq_mul] using hsj.1))
    linarith only [hh, hr]
  have hj : |S.1.2 j - row| ≤ 4 * r := by
    have hh := (abs_sub_le (S.1.2 j) (roadCoordB g ((1 / n) • walkPoint R i)) row).trans
      (add_le_add (by simpa only [map_smul, smul_eq_mul, abs_sub_comm] using hsj.2)
        (by simpa only [map_smul, smul_eq_mul] using hri.2))
    linarith only [hh, hr]
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  exact ⟨i, j, by
    refine ⟨?_, ?_, ?_, ?_, hij⟩ <;> linarith only [hi'.1, hi'.2, hj'.1, hj'.2]⟩

end AhlbergHoffman.Strict.Roads
