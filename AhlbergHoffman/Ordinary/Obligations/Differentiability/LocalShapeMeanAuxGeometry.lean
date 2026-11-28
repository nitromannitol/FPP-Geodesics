/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Shape.Cylinder

/-! # Geometry of a column in the local mean shape estimate -/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal AhlbergHoffman.Shape

namespace AhlbergHoffman.Ordinary.LocalShapeMeanAux

theorem norm_le_coordinates (z : ℤ × ℤ) :
    ‖toPlane z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  have hn := Convex.norm_sq_eq (toPlane z)
  rw [toPlane_apply_zero, toPlane_apply_one] at hn
  nlinarith [norm_nonneg (toPlane z), abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ),
    sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ),
    mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 : ℝ))]

theorem column_norm_le (A : ℤ × ℤ) (c y₁ y₂ y : ℤ) (D K s : ℝ)
    (hc : |((c - A.1 : ℤ) : ℝ)| ≤ D * s)
    (hy₁ : |((y₁ - A.2 : ℤ) : ℝ)| ≤ K * s)
    (hy₂ : ((y₂ - y₁ : ℤ) : ℝ) ≤ K * s) (hy : y ∈ Finset.Icc y₁ y₂) :
    ‖toPlane ((c, y) - A)‖ ≤ (D + 2 * K) * s := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hy
  have hyl : (0 : ℝ) ≤ ((y - y₁ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hlo
  have hyh : ((y - y₁ : ℤ) : ℝ) ≤ ((y₂ - y₁ : ℤ) : ℝ) := by
    exact_mod_cast sub_le_sub_right hhi y₁
  have he : ((y - A.2 : ℤ) : ℝ) = ((y - y₁ : ℤ) : ℝ) + ((y₁ - A.2 : ℤ) : ℝ) := by
    push_cast
    ring
  have hcoord := abs_add_le ((y - y₁ : ℤ) : ℝ) ((y₁ - A.2 : ℤ) : ℝ)
  rw [← he, abs_of_nonneg hyl] at hcoord
  have hn := norm_le_coordinates ((c, y) - A)
  simp only [Prod.fst_sub, Prod.snd_sub] at hn
  linarith

theorem column_length_le (A : ℤ × ℤ) (c y₁ y₂ : ℤ) (D K s : ℝ)
    (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hc : |((c - A.1 : ℤ) : ℝ)| ≤ D * s)
    (hy₁ : |((y₁ - A.2 : ℤ) : ℝ)| ≤ K * s)
    (hy₂ : ((y₂ - y₁ : ℤ) : ℝ) ≤ K * s) :
    (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ) ≤
      (D + 2 * K) * s := by
  have hn : ((y₂ - y₁).toNat : ℝ) ≤ K * s := by
    by_cases h : 0 ≤ y₂ - y₁
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      exact hy₂
    · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]
      exact mul_nonneg hK hs
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs]
  linarith

end AhlbergHoffman.Ordinary.LocalShapeMeanAux
