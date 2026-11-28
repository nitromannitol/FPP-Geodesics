/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Paths
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Coordinates
public import AhlbergHoffman.A2.PartC.MidpointAux.Walks

/-! # Spacing the marked points on the integer transversal

The marks are `x i = (i ℓ) • rotZ ξ`. Distinct marks have zero normal
coordinate and distance at least `ℓ`, since a nonzero integer vector
has Euclidean norm at least one.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

def expectationTransverseShift (ξ : ℤ × ℤ) (ℓ : ℕ) (i : ℕ) : ℤ × ℤ :=
  ((i : ℤ) * (ℓ : ℤ)) • rotZ ξ

theorem expectation_integer_norm_ge_one {z : ℤ × ℤ} (hz : z ≠ 0) :
    1 ≤ ‖toPlane z‖ := by
  have hsup : (1 : ℤ) ≤ max |z.1| |z.2| := by
    by_contra h
    apply hz
    have hmax : max |z.1| |z.2| ≤ 0 := by omega
    exact Prod.ext
      (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax) (abs_nonneg _)))
      (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax) (abs_nonneg _)))
  have hcast : (1 : ℝ) ≤ (max |z.1| |z.2| : ℤ) := by exact_mod_cast hsup
  exact hcast.trans (by simpa only [Int.cast_max, Int.cast_abs] using toPlane_max_abs_le_norm z)

theorem expectation_shift_difference (ξ : ℤ × ℤ) (ℓ i j : ℕ) :
    expectationTransverseShift ξ ℓ j - expectationTransverseShift ξ ℓ i =
      (((j : ℤ) - (i : ℤ)) * (ℓ : ℤ)) • rotZ ξ := by
  rw [expectationTransverseShift, expectationTransverseShift, ← sub_smul, ← sub_mul]

theorem expectation_shift_normal_zero (ξ : ℤ × ℤ) (ℓ i j : ℕ) :
    dotZ ξ (expectationTransverseShift ξ ℓ j - expectationTransverseShift ξ ℓ i) = 0 := by
  rw [expectation_shift_difference, RowVelocity.dotZ_zsmul, RowVelocity.dotZ_rotZ, mul_zero]

theorem expectation_shift_distance {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ)
    (ℓ : ℕ) {i j : ℕ} (hij : i ≠ j) :
    (ℓ : ℝ) ≤ ‖toPlane (expectationTransverseShift ξ ℓ j - expectationTransverseShift ξ ℓ i)‖ := by
  have hη := expectation_integer_norm_ge_one (RowVelocity.rotZ_ne_zero hξ)
  have hdiff : (1 : ℤ) ≤ |(j : ℤ) - (i : ℤ)| := by
    have hcast : (j : ℤ) ≠ (i : ℤ) := by exact_mod_cast hij.symm
    have hpos : (0 : ℤ) < |(j : ℤ) - (i : ℤ)| := abs_pos.mpr (sub_ne_zero.mpr hcast)
    omega
  have hdiffReal : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by exact_mod_cast hdiff
  rw [expectation_shift_difference, R418.toPlane_zsmul, norm_smul, Real.norm_eq_abs,
    Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    abs_mul]
  simp only [abs_of_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  calc
    (ℓ : ℝ) = (1 : ℝ) * ℓ * 1 := by ring
    _ ≤ |(j : ℝ) - (i : ℝ)| * ℓ * ‖toPlane (rotZ ξ)‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiffReal (Nat.cast_nonneg ℓ)) hη
        (by norm_num) (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg ℓ))

end AhlbergHoffman.A2.PartC
