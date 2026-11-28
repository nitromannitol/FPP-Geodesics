/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxMoments
public import AhlbergHoffman.R418.Basic.Plane

/-!
# Uniform deterministic bounds for the translated column intervals
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- A coefficient large enough for the geometry at both end sites. -/
def boxCoefficient (D M : ℕ) (R : ℝ) : ℝ := D + M + 3 * R + 8

theorem boxCoefficient_pos (D M : ℕ) {R : ℝ} (hR : 0 < R) : 0 < boxCoefficient D M R := by
  unfold boxCoefficient
  positivity

/-- The strip spacing is bounded by a constant times the scale. -/
theorem spacing_le (R : ℝ) (hR : 0 < R) (s : ℕ) (hs : 1 ≤ s) :
    (⌈(2 * R + 4) * s⌉₊ : ℝ) ≤ (2 * R + 5) * s := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 * R + 4) * (s : ℝ) by positivity)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith only [hceil, hs']

/-- Uniform interval bounds for any root whose transverse coordinate has the required size. -/
theorem column_interval_uniform (b R : ℝ) (hb : |b| ≤ 1) (hR : 0 < R)
    (D M s l : ℕ) (hs : 1 ≤ s) (A : ℤ × ℤ) (c : ℤ)
    (hd : |((c - A.1 : ℤ) : ℝ)| ≤ D * s) (hm : |R413.rc b A| ≤ M * s + 1) :
    |((⌈b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - R * s⌉ - A.2 : ℤ) : ℝ)| ≤
        boxCoefficient D M R * (l + 1) * s ∧
    ((⌊b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) + R * s⌋ -
        ⌈b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - R * s⌉ : ℤ) : ℝ) ≤
        boxCoefficient D M R * (l + 1) * s ∧
    ∀ y ∈ Finset.Icc ⌈b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - R * s⌉
        ⌊b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) + R * s⌋,
      |((y - A.2 : ℤ) : ℝ)| ≤ boxCoefficient D M R * (l + 1) * s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hh := spacing_le R hR s hs
  obtain ⟨hlo, hlen, hy⟩ := column_interval_bounds b R
    ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) s ((D : ℝ) * s) ((M : ℝ) * s + 1) A c
    hb (mul_nonneg hR.le (Nat.cast_nonneg s)) hd hm
  simp only [Nat.cast_mul] at hlo hy hlen ⊢
  have ht0 : (0 : ℝ) ≤ (l : ℝ) * (⌈(2 * R + 4) * s⌉₊ : ℝ) := by positivity
  simp only [abs_of_nonneg ht0] at hlo hy
  have hspacing := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l)
  have hbase : (D : ℝ) * s + (l : ℝ) * ⌈(2 * R + 4) * s⌉₊ + ((M : ℝ) * s + 1) + R * s + 1 ≤
      boxCoefficient D M R * (l + 1) * s := by
    have hconst : (D : ℝ) * s + ((M : ℝ) * s + 1) + R * s + 1 ≤
        boxCoefficient D M R * s := by
      unfold boxCoefficient
      have hRs : 0 ≤ R * (s : ℝ) := by positivity
      nlinarith only [hRs, hs']
    have hcoef : 2 * R + 5 ≤ boxCoefficient D M R := by
      unfold boxCoefficient
      have hd0 := Nat.cast_nonneg (α := ℝ) D
      have hm0 := Nat.cast_nonneg (α := ℝ) M
      linarith only [hd0, hm0, hR]
    have hl := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)) (Nat.cast_nonneg l)
    nlinarith only [hconst, hl, hspacing]
  refine ⟨hlo.trans hbase, ?_, fun y hy' => (hy y hy').trans (le_trans (by linarith) hbase)⟩
  have hcoef := boxCoefficient_pos D M hR
  unfold boxCoefficient at hcoef ⊢
  have hDs : 0 ≤ (D : ℝ) * s := mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg s)
  have hMs : 0 ≤ (M : ℝ) * s := mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg s)
  have hls : 0 ≤ (D + M + 3 * R + 8) * (l : ℝ) * s := by positivity
  nlinarith only [hlen, hDs, hMs, hls, hR, hs']

/-- Either rounded end site has transverse coordinate of size at most `Ms + 1`. -/
theorem endSite_abs_rc (b σ : ℝ) (hσ : |σ| = 1) (M D s : ℕ) (i : ℤ) :
    |R413.rc b (leftSite b σ M D s i)| ≤ M * s + 1 ∧
    |R413.rc b (rightSite b σ M D s i)| ≤ M * s + 1 := by
  have hprod : |σ * M * s| = (M : ℝ) * s := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (Nat.cast_nonneg M),
      abs_of_nonneg (Nat.cast_nonneg s)]
  constructor
  · have h := abs_sub (R413.rc b (leftSite b σ M D s i) + σ * M * s) (σ * M * s)
    rw [add_sub_cancel_right, hprod] at h
    linarith only [h, leftSite_rc b σ M D s i]
  · have h := abs_add_le (R413.rc b (rightSite b σ M D s i) - σ * M * s) (σ * M * s)
    rw [sub_add_cancel, hprod] at h
    linarith only [h, rightSite_rc b σ M D s i]

/-- A planar norm is bounded by a constant times the sum of the coordinate magnitudes. -/
theorem exists_norm_le_coordinates (μ : PlaneNorm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℤ × ℤ, μ.1 (toPlane V) ≤ C * (|(V.1 : ℝ)| + |(V.2 : ℝ)|) := by
  obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
  exact ⟨C, hC0, fun V => (hC _).trans (mul_le_mul_of_nonneg_left
    (R418.norm_toPlane_le_abs_add_abs V) hC0)⟩

end AhlbergHoffman.Ordinary.CrossingEstimateAux
