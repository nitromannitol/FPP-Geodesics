/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Plane
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! # Hysteresis row selection and variation

This file contains the measure-free finite tracker, its variation bound,
incidence counts, adjacency, forward displacement and wall-label increase.

The finite tracker keeps its row inside the central band and resets to the nearest
row outside it. A telescoping tracking-error potential pays all row changes without
charging once per fine interval. Subsequences cannot increase variation.
-/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.Geometry

def nearestRow (σ y : ℝ) : ℤ := round (y/σ)

def hysteresisStep (σ b y : ℝ) (row : ℤ) : ℤ :=
  if |y-σ*row| ≤ b then row else nearestRow σ y

def hysteresisRows (σ b : ℝ) (y : ℕ → ℝ) : ℕ → ℤ
  | 0 => nearestRow σ (y 0)
  | i+1 => hysteresisStep σ b (y (i+1)) (hysteresisRows σ b y i)

theorem nearestRow_error {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    |y-σ*nearestRow σ y| ≤ σ/2 := by
  calc
    |y-σ*nearestRow σ y| = |σ*(y/σ-(nearestRow σ y : ℝ))| := by congr 1; field_simp
    _ = σ*|y/σ-(nearestRow σ y : ℝ)| := by rw [abs_mul,abs_of_pos hσ]
    _ ≤ σ*(1/2) := mul_le_mul_of_nonneg_left (by simpa only [nearestRow] using abs_sub_round (y/σ)) hσ.le
    _ = _ := by ring

theorem hysteresisStep_error {σ b : ℝ} (hσ : 0 < σ) (hb : σ/2 ≤ b) (y : ℝ) (r : ℤ) :
    |y-σ*hysteresisStep σ b y r| ≤ b := by
  unfold hysteresisStep
  split_ifs with h
  · exact h
  · exact (nearestRow_error hσ y).trans hb

theorem hysteresisRows_error {σ b : ℝ} (hσ : 0 < σ) (hb : σ/2 ≤ b)
    (y : ℕ → ℝ) (i : ℕ) : |y i-σ*hysteresisRows σ b y i| ≤ b := by
  cases i with
  | zero => exact (nearestRow_error hσ _).trans hb
  | succ i => exact hysteresisStep_error hσ hb _ _

/-- Charge for one step, including held rows. -/
theorem hysteresis_step_charge {σ b x y : ℝ} (hσ : 0 < σ) (hb : σ/2 < b) (r : ℤ) :
    σ*|(hysteresisStep σ b y r : ℝ)-r| ≤
      (1+σ/(b-σ/2))*(|y-x|+|x-σ*r|-|y-σ*hysteresisStep σ b y r|) := by
  let r' := hysteresisStep σ b y r
  let D := |y-x|+|x-σ*r|-|y-σ*r'|
  have hgap : 0 < b-σ/2 := sub_pos.2 hb
  have htri : |y-σ*r| ≤ |y-x|+|x-σ*r| := by
    have heq : y-σ*r = (y-x)+(x-σ*r) := by ring
    rw [heq]
    exact abs_add_le _ _
  by_cases hkeep : |y-σ*r| ≤ b
  · have hr : r' = r := ite_eq_left hkeep
    change σ*|(r' : ℝ)-r| ≤ (1+σ/(b-σ/2))*D
    rw [hr,sub_self,abs_zero,mul_zero]
    apply mul_nonneg (by positivity)
    dsimp [D]
    rw [hr]
    linarith only [htri]
  · have hr : r' = nearestRow σ y := ite_eq_right hkeep
    have herr : |y-σ*r'| ≤ σ/2 := by rw [hr]; exact nearestRow_error hσ y
    have hD : b-σ/2 ≤ D := by
      have hbad := not_le.1 hkeep
      dsimp [D]
      linarith only [hbad,htri,herr]
    have hstep : σ*|(r' : ℝ)-r| ≤ D+σ := by
      have h' : σ*|(r' : ℝ)-r| ≤ |y-σ*r|+|y-σ*r'| := by
        calc
          _ = |σ*((r' : ℝ)-r)| := by rw [abs_mul,abs_of_pos hσ]
          _ = |(y-σ*r)-(y-σ*r')| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      dsimp [D]
      linarith only [h',htri,herr]
    have hpay : σ ≤ (σ/(b-σ/2))*D := by
      have h := mul_le_mul_of_nonneg_left hD (div_nonneg hσ.le hgap.le)
      rw [div_mul_cancel₀ _ hgap.ne'] at h
      exact h
    change σ*|(r' : ℝ)-r| ≤ (1+σ/(b-σ/2))*D
    nlinarith only [hstep,hpay]

/-- Total row-index variation, paid by transverse variation and one initial
tracking error. The constant is independent of the number of fine pieces. -/
theorem hysteresis_variation_bound {σ b : ℝ} (hσ : 0 < σ) (hb : σ/2 < b)
    (y : ℕ → ℝ) (m : ℕ) :
    σ*(∑ i ∈ range m, |(hysteresisRows σ b y (i+1) : ℝ)-hysteresisRows σ b y i|) ≤
      (1+σ/(b-σ/2))*((∑ i ∈ range m, |y (i+1)-y i|)+σ/2) := by
  let r := hysteresisRows σ b y
  let E (i : ℕ) := |y i-σ*r i|
  let C := 1+σ/(b-σ/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hstep i := hysteresis_step_charge (x := y i) (y := y (i+1)) hσ hb (r i)
  have htelescope : (∑ i ∈ range m, (|y (i+1)-y i|+E i-E (i+1))) =
      (∑ i ∈ range m, |y (i+1)-y i|)+E 0-E m := by
    induction m with
    | zero => simp only [sum_range_zero]; ring
    | succ m ih => rw [sum_range_succ,sum_range_succ,ih]; ring
  calc
    _ = ∑ i ∈ range m, σ*|(r (i+1) : ℝ)-r i| := mul_sum _ _ _
    _ ≤ ∑ i ∈ range m, C*(|y (i+1)-y i|+E i-E (i+1)) :=
      sum_le_sum (fun i _ => hstep i)
    _ = C*((∑ i ∈ range m, |y (i+1)-y i|)+E 0-E m) := by rw [← mul_sum,htelescope]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      have he : E 0 ≤ σ/2 := nearestRow_error hσ _
      have hem : 0 ≤ E m := abs_nonneg _
      linarith only [he,hem]) hC

/-- Good fine submotions force a coarse regular piece to cross the
positive first-coordinate face. The source uses δ=2*varrho. -/
theorem regular_piece_forward {κ δ D x y : ℝ} (hκ : 0 ≤ κ) (hκhalf : κ ≤ 1/2)
    (hδ : 0 ≤ δ) (hD : 6*δ < D)
    (hx : -2*δ ≤ x) (hy : |y| ≤ κ*x+2*(1+κ)*δ)
    (hsize : D ≤ max |x| |y|) : D ≤ x := by
  by_contra! hsmall
  have hpos : 0 < D := lt_of_le_of_lt (by positivity) hD
  have habsx : |x| < D := abs_lt.2 ⟨by linarith only [hx,hδ,hD],hsmall⟩
  have hκD := mul_le_mul_of_nonneg_right hκhalf hpos.le
  have hκδ := mul_le_mul_of_nonneg_right hκhalf hδ
  have hκx := mul_le_mul_of_nonneg_left hsmall.le hκ
  have habsy : |y| < D := by nlinarith only [hy,hκD,hκδ,hκx,hD]
  exact (not_lt_of_ge hsize (max_lt habsx habsy)).elim

end AhlbergHoffman.Strict.R415.Geometry
