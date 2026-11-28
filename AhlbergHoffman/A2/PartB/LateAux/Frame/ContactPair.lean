/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.PlaneGeometry
public import AhlbergHoffman.A2.PartB.LateAux.Frame.ContactSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oriented geometry of contact directions

The signed slope chart preserves the order of contact directions and bounds
the angle between any two of them by a right angle.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

noncomputable def contactCoefficientSquare (q : Plane →L[ℝ] ℝ) : ℝ :=
  (q !₂[(1 : ℝ), 0]) ^ 2 + (q !₂[0, 1]) ^ 2

theorem contactCoefficientSquare_pos (q : Plane →L[ℝ] ℝ)
    (hq : ∃ p : Plane, q p = 1) : 0 < contactCoefficientSquare q := by
  let a := q !₂[(1 : ℝ), 0]
  let b := q !₂[0, 1]
  have hcoord (x : Plane) : q x = a * x 0 + b * x 1 := by
    simpa only [a, b] using continuousLinearMap_coordinates q x
  obtain ⟨p, hp⟩ := hq
  by_contra hnot
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hz : a ^ 2 + b ^ 2 = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have : q p = 0 := by rw [hcoord, ha, hb]; ring
  linarith [hp, this]

theorem contact_det_identity (q : Plane →L[ℝ] ℝ) (u v : Plane) :
    contactCoefficientSquare q * planeDet u v =
      q u * (-q (planeRot v)) - (-q (planeRot u)) * q v := by
  let a := q !₂[(1 : ℝ), 0]
  let b := q !₂[0, 1]
  have hcoord (x : Plane) : q x = a * x 0 + b * x 1 := by
    simpa only [a, b] using continuousLinearMap_coordinates q x
  have hrot (x : Plane) : -q (planeRot x) = a * x 1 - b * x 0 := by
    rw [hcoord]
    simp only [planeRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hcoord u, hcoord v, hrot u, hrot v]
  dsimp [contactCoefficientSquare, planeDet, a, b]
  ring

theorem contact_dot_identity (q : Plane →L[ℝ] ℝ) (u v : Plane) :
    contactCoefficientSquare q * planeDot u v =
      q u * q v + (-q (planeRot u)) * (-q (planeRot v)) := by
  let a := q !₂[(1 : ℝ), 0]
  let b := q !₂[0, 1]
  have hcoord (x : Plane) : q x = a * x 0 + b * x 1 := by
    simpa only [a, b] using continuousLinearMap_coordinates q x
  have hrot (x : Plane) : -q (planeRot x) = a * x 1 - b * x 0 := by
    rw [hcoord]
    simp only [planeRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hcoord u, hcoord v, hrot u, hrot v]
  dsimp [contactCoefficientSquare, planeDot, a, b]
  ring

theorem contactSlope_value_mul (q : Plane →L[ℝ] ℝ) {u : Plane}
    (hu : q u ≠ 0) : contactSlope q u * q u = -q (planeRot u) := by
  dsimp [contactSlope]
  field_simp [hu]

theorem contactSlope_det_formula (q : Plane →L[ℝ] ℝ) {u v : Plane}
    (hu : q u ≠ 0) (hv : q v ≠ 0) :
    contactCoefficientSquare q * planeDet u v =
      q u * q v * (contactSlope q v - contactSlope q u) := by
  rw [contact_det_identity]
  rw [← contactSlope_value_mul q hv, ← contactSlope_value_mul q hu]
  ring

theorem contactSlope_dot_formula (q : Plane →L[ℝ] ℝ) {u v : Plane}
    (hu : q u ≠ 0) (hv : q v ≠ 0) :
    contactCoefficientSquare q * planeDot u v =
      q u * q v * (1 + contactSlope q u * contactSlope q v) := by
  rw [contact_dot_identity]
  rw [← contactSlope_value_mul q hu, ← contactSlope_value_mul q hv]
  dsimp [contactSlope]
  field_simp [hu, hv]

theorem contactSlope_det_nonneg_of_le (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u v : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (hle : contactSlope q u ≤ contactSlope q v) : 0 ≤ planeDet u v := by
  have hqu := contact_value_positive μ q hu
  have hqv := contact_value_positive μ q hv
  have hS : 0 < contactCoefficientSquare q :=
    contactCoefficientSquare_pos q ⟨hq.choose, hq.choose_spec.2.1⟩
  have hformula := contactSlope_det_formula q hqu.ne' hqv.ne'
  have hmul : 0 ≤ contactCoefficientSquare q * planeDet u v := by
    rw [hformula]
    exact mul_nonneg (mul_nonneg hqu.le hqv.le) (sub_nonneg.mpr hle)
  have hdiv : planeDet u v =
      (contactCoefficientSquare q * planeDet u v) / contactCoefficientSquare q := by
    field_simp [hS.ne']
  rw [hdiv]
  exact div_nonneg hmul hS.le

theorem contactSlope_det_pos_of_lt (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u v : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (hlt : contactSlope q u < contactSlope q v) : 0 < planeDet u v := by
  have hqu := contact_value_positive μ q hu
  have hqv := contact_value_positive μ q hv
  have hS : 0 < contactCoefficientSquare q :=
    contactCoefficientSquare_pos q ⟨hq.choose, hq.choose_spec.2.1⟩
  have hformula := contactSlope_det_formula q hqu.ne' hqv.ne'
  have hmul : 0 < contactCoefficientSquare q * planeDet u v := by
    rw [hformula]
    exact mul_pos (mul_pos hqu hqv) (sub_pos.mpr hlt)
  have hdiv : planeDet u v =
      (contactCoefficientSquare q * planeDet u v) / contactCoefficientSquare q := by
    field_simp [hS.ne']
  rw [hdiv]
  exact div_pos hmul hS

theorem contactSlope_dot_nonneg (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u v : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q) : 0 ≤ planeDot u v := by
  have hqu := contact_value_positive μ q hu
  have hqv := contact_value_positive μ q hv
  have hsu := abs_contactSlope_le_one μ hrot hq hu
  have hsv := abs_contactSlope_le_one μ hrot hq hv
  have hS : 0 < contactCoefficientSquare q :=
    contactCoefficientSquare_pos q ⟨hq.choose, hq.choose_spec.2.1⟩
  have hprod : |contactSlope q u * contactSlope q v| ≤ 1 := by
    calc
      |contactSlope q u * contactSlope q v| =
          |contactSlope q u| * |contactSlope q v| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hsu hsv (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hfac : 0 ≤ 1 + contactSlope q u * contactSlope q v := by
    have := (abs_le.mp hprod).1
    linarith
  have hformula := contactSlope_dot_formula q hqu.ne' hqv.ne'
  have hmul : 0 ≤ contactCoefficientSquare q * planeDot u v := by
    rw [hformula]
    exact mul_nonneg (mul_nonneg hqu.le hqv.le) hfac
  have hdiv : planeDot u v =
      (contactCoefficientSquare q * planeDot u v) / contactCoefficientSquare q := by
    field_simp [hS.ne']
  rw [hdiv]
  exact div_nonneg hmul hS.le

end AhlbergHoffman.A2.PartB.Late
