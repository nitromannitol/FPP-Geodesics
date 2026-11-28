/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.ContactPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive combinations in a planar sector

Two ordered non-opposite directions span their intervening sector by positive
linear combinations. Strict endpoint margins persist across the sector.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem plane_decompose_of_det_ne {u v w : Plane}
    (hdet : planeDet u v ≠ 0) :
    w = (planeDet w v / planeDet u v) • u +
      (planeDet u w / planeDet u v) • v := by
  have hden : v 1 * u 0 - v 0 * u 1 ≠ 0 := by
    have heq : planeDet u v = v 1 * u 0 - v 0 * u 1 := by
      dsimp [planeDet]
      ring
    rw [heq] at hdet
    exact hdet
  ext i
  fin_cases i
  · dsimp [planeDet, smul_eq_mul]
    field_simp [hden]
    ring
  · dsimp [planeDet, smul_eq_mul]
    field_simp [hden]
    ring

theorem frame_quadrant_of_between (A : Plane ≃ₗᵢ[ℝ] Plane)
    {u v w : Plane} {d : ℝ}
    (hd : 0 < d) (hdet : planeDet u v = d)
    (hu0 : 0 ≤ (A u) 0) (hu1 : (A u) 1 ≤ 0)
    (hv0 : 0 ≤ (A v) 0) (hv1 : (A v) 1 ≤ 0)
    (huw : 0 ≤ planeDet u w) (hwv : 0 ≤ planeDet w v) :
    0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0 := by
  let α := planeDet w v / d
  let β := planeDet u w / d
  have hα : 0 ≤ α := div_nonneg hwv hd.le
  have hβ : 0 ≤ β := div_nonneg huw hd.le
  have hdecomp := plane_decompose_of_det_ne (u := u) (v := v) (w := w) (by rw [hdet]; exact ne_of_gt hd)
  have hmap : A w = α • A u + β • A v := by
    rw [hdecomp, map_add, map_smul, map_smul, hdet]
  constructor
  · rw [hmap]
    change 0 ≤ α * (A u) 0 + β * (A v) 0
    exact add_nonneg (mul_nonneg hα hu0) (mul_nonneg hβ hv0)
  · rw [hmap]
    change α * (A u) 1 + β * (A v) 1 ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hu1)
      (mul_nonpos_of_nonneg_of_nonpos hβ hv1)

theorem exists_strict_margin_for_endpoints {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    ∃ c : ℝ, 0 < c ∧ c * y₁ < x₁ ∧ c * x₁ < y₁ ∧
      c * y₂ < x₂ ∧ c * x₂ < y₂ := by
  let r₁ := x₁ / y₁
  let r₂ := y₁ / x₁
  let r₃ := x₂ / y₂
  let r₄ := y₂ / x₂
  let r := min (min r₁ r₂) (min r₃ r₄)
  let c := r / 2
  have hr₁ : 0 < r₁ := div_pos hx₁ hy₁
  have hr₂ : 0 < r₂ := div_pos hy₁ hx₁
  have hr₃ : 0 < r₃ := div_pos hx₂ hy₂
  have hr₄ : 0 < r₄ := div_pos hy₂ hx₂
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hrle₁ : r ≤ r₁ := by dsimp [r]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hrle₂ : r ≤ r₂ := by dsimp [r]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hrle₃ : r ≤ r₃ := by dsimp [r]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrle₄ : r ≤ r₄ := by dsimp [r]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hcy₁ : c * y₁ < x₁ := by
    have hcr : c ≤ r₁ / 2 := by dsimp [c]; exact div_le_div_of_nonneg_right hrle₁ (by norm_num)
    have hm : c * y₁ ≤ (r₁ / 2) * y₁ := mul_le_mul_of_nonneg_right hcr hy₁.le
    have heq : (r₁ / 2) * y₁ = x₁ / 2 := by dsimp [r₁]; field_simp [hy₁.ne']
    rw [heq] at hm
    linarith
  have hcx₁ : c * x₁ < y₁ := by
    have hcr : c ≤ r₂ / 2 := by dsimp [c]; exact div_le_div_of_nonneg_right hrle₂ (by norm_num)
    have hm : c * x₁ ≤ (r₂ / 2) * x₁ := mul_le_mul_of_nonneg_right hcr hx₁.le
    have heq : (r₂ / 2) * x₁ = y₁ / 2 := by dsimp [r₂]; field_simp [hx₁.ne']
    rw [heq] at hm
    linarith
  have hcy₂ : c * y₂ < x₂ := by
    have hcr : c ≤ r₃ / 2 := by dsimp [c]; exact div_le_div_of_nonneg_right hrle₃ (by norm_num)
    have hm : c * y₂ ≤ (r₃ / 2) * y₂ := mul_le_mul_of_nonneg_right hcr hy₂.le
    have heq : (r₃ / 2) * y₂ = x₂ / 2 := by dsimp [r₃]; field_simp [hy₂.ne']
    rw [heq] at hm
    linarith
  have hcx₂ : c * x₂ < y₂ := by
    have hcr : c ≤ r₄ / 2 := by dsimp [c]; exact div_le_div_of_nonneg_right hrle₄ (by norm_num)
    have hm : c * x₂ ≤ (r₄ / 2) * x₂ := mul_le_mul_of_nonneg_right hcr hx₂.le
    have heq : (r₄ / 2) * x₂ = y₂ / 2 := by dsimp [r₄]; field_simp [hx₂.ne']
    rw [heq] at hm
    linarith
  exact ⟨c, hc, hcy₁, hcx₁, hcy₂, hcx₂⟩

theorem strict_margin_of_nonnegative_combinations {x₁ y₁ x₂ y₂ α β c : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hcy₁ : c * y₁ < x₁) (hcx₁ : c * x₁ < y₁)
    (hcy₂ : c * y₂ < x₂) (hcx₂ : c * x₂ < y₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : 0 < α + β) :
    c * |-(α * y₁ + β * y₂)| < α * x₁ + β * x₂ ∧
      c * (α * x₁ + β * x₂) < α * y₁ + β * y₂ := by
  have hpositive : 0 < α * x₁ + β * x₂ := by
    rcases lt_or_eq_of_le hα with hα' | hα'
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' hx₁) (mul_nonneg hβ hx₂.le)
    · have hβ' : 0 < β := by nlinarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα hx₁.le) (mul_pos hβ' hx₂)
  have hypositive : 0 < α * y₁ + β * y₂ := by
    rcases lt_or_eq_of_le hα with hα' | hα'
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' hy₁) (mul_nonneg hβ hy₂.le)
    · have hβ' : 0 < β := by nlinarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα hy₁.le) (mul_pos hβ' hy₂)
  have hsum₁ : α * (c * y₁) + β * (c * y₂) < α * x₁ + β * x₂ := by
    rcases lt_or_eq_of_le hα with hα' | hα'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hcy₁ hα')
        (mul_le_mul_of_nonneg_left hcy₂.le hβ)
    · have hβ' : 0 < β := by nlinarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hcy₁.le hα)
        (mul_lt_mul_of_pos_left hcy₂ hβ')
  have hsum₂ : α * (c * x₁) + β * (c * x₂) < α * y₁ + β * y₂ := by
    rcases lt_or_eq_of_le hα with hα' | hα'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hcx₁ hα')
        (mul_le_mul_of_nonneg_left hcx₂.le hβ)
    · have hβ' : 0 < β := by nlinarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hcx₁.le hα)
        (mul_lt_mul_of_pos_left hcx₂ hβ')
  constructor
  · rw [abs_neg, abs_of_nonneg (le_of_lt hypositive)]
    calc
      c * (α * y₁ + β * y₂) = α * (c * y₁) + β * (c * y₂) := by ring
      _ < α * x₁ + β * x₂ := hsum₁
  · calc
      c * (α * x₁ + β * x₂) = α * (c * x₁) + β * (c * x₂) := by ring
      _ < α * y₁ + β * y₂ := hsum₂

end AhlbergHoffman.A2.PartB.Late
