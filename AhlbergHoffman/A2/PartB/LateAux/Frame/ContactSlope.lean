/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Rotation
public import AhlbergHoffman.Statements.IsSupporting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar chart on a contact arc

The chart records the signed quarter-turn value of a supporting functional,
divided by its positive value on a contact direction.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem continuous_planeRot : Continuous (AhlbergHoffman.A2.planeRot : Plane → Plane) := by
  fun_prop [AhlbergHoffman.A2.planeRot]

theorem continuousLinearMap_coordinates (q : Plane →L[ℝ] ℝ) (x : Plane) :
    q x = q !₂[(1 : ℝ), 0] * x 0 + q !₂[0, 1] * x 1 := by
  have hx : x = x 0 • !₂[(1 : ℝ), 0] + x 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  calc
    q x = q (x 0 • !₂[(1 : ℝ), 0] + x 1 • !₂[0, 1]) := congrArg q hx
    _ = x 0 * q !₂[(1 : ℝ), 0] + x 1 * q !₂[0, 1] := by
      simp only [map_add, map_smul, smul_eq_mul]
    _ = q !₂[(1 : ℝ), 0] * x 0 + q !₂[0, 1] * x 1 := by ring

theorem supporting_functional_le (μ : PlaneNorm) (q : Plane →L[ℝ] ℝ)
    (hq : IsSupporting μ q) (x : Plane) : q x ≤ μ.1 x := by
  have hxnonneg : 0 ≤ μ.1 x := apply_nonneg μ.1 x
  by_cases hxzero : μ.1 x = 0
  · have hx0 : x = 0 := μ.2 x hxzero
    simp [hx0]
  · have hxpos : 0 < μ.1 x := lt_of_le_of_ne hxnonneg (Ne.symm hxzero)
    obtain ⟨p, hpμ, hpq, hball⟩ := hq
    have hscale : μ.1 ((μ.1 x)⁻¹ • x) = 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos,
        inv_mul_cancel₀ hxpos.ne']
    have hqscale := hball ((μ.1 x)⁻¹ • x) (by rw [hscale])
    have hqscale' : q x / μ.1 x ≤ 1 := by
      calc
        q x / μ.1 x = (μ.1 x)⁻¹ * q x := by ring
        _ = q ((μ.1 x)⁻¹ • x) := by rw [map_smul, smul_eq_mul]
        _ ≤ 1 := hqscale
    simpa only [one_mul] using (div_le_iff₀ hxpos).mp hqscale'

theorem contact_value_positive (μ : PlaneNorm) (q : Plane →L[ℝ] ℝ) {u : Plane}
    (hu : u ∈ contactArc μ q) : 0 < q u := by
  have hu0 : u ≠ 0 := by
    intro h
    have huNorm := hu.1
    rw [h, norm_zero] at huNorm
    norm_num at huNorm
  have hμu0 : μ.1 u ≠ 0 := by
    intro h
    exact hu0 (μ.2 u h)
  rw [← hu.2]
  exact lt_of_le_of_ne (apply_nonneg μ.1 u) (Ne.symm hμu0)

theorem contact_quarter_turn_bound (μ : PlaneNorm) (hrot :
    ∀ x : Plane, μ.1 (AhlbergHoffman.A2.planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u : Plane}
    (hu : u ∈ contactArc μ q) : |q (AhlbergHoffman.A2.planeRot u)| ≤ q u := by
  have hpos := contact_value_positive μ q hu
  have hrotμ := hrot u
  have hμpos : 0 < μ.1 u := by rw [hu.2]; exact hpos
  have hscale : μ.1 ((μ.1 u)⁻¹ • AhlbergHoffman.A2.planeRot u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμpos,
      hrotμ, inv_mul_cancel₀ hμpos.ne']
  have hscaleNeg : μ.1 ((μ.1 u)⁻¹ • (-AhlbergHoffman.A2.planeRot u)) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμpos,
      map_neg_eq_map, hrotμ, inv_mul_cancel₀ hμpos.ne']
  obtain ⟨p, hpμ, hpq, hball⟩ := hq
  have hplus := hball ((μ.1 u)⁻¹ • AhlbergHoffman.A2.planeRot u) (by rw [hscale])
  have hminus := hball ((μ.1 u)⁻¹ • (-AhlbergHoffman.A2.planeRot u)) (by rw [hscaleNeg])
  have hqplus : q (AhlbergHoffman.A2.planeRot u) / μ.1 u ≤ 1 := by
    calc
      q (AhlbergHoffman.A2.planeRot u) / μ.1 u =
          (μ.1 u)⁻¹ * q (AhlbergHoffman.A2.planeRot u) := by ring
      _ = q ((μ.1 u)⁻¹ • AhlbergHoffman.A2.planeRot u) := by
        rw [map_smul, smul_eq_mul]
      _ ≤ 1 := hplus
  have hqminus : -q (AhlbergHoffman.A2.planeRot u) / μ.1 u ≤ 1 := by
    calc
      -q (AhlbergHoffman.A2.planeRot u) / μ.1 u =
          (μ.1 u)⁻¹ * q (-AhlbergHoffman.A2.planeRot u) := by
            rw [map_neg]
            ring
      _ = q ((μ.1 u)⁻¹ • (-AhlbergHoffman.A2.planeRot u)) := by
        rw [map_smul, smul_eq_mul]
      _ ≤ 1 := hminus
  have hupper := (div_le_iff₀ hμpos).mp hqplus
  have hlower := (div_le_iff₀ hμpos).mp hqminus
  rw [hu.2] at hupper hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The signed ratio of the rotated support value to the support value. -/
noncomputable def contactSlope (q : Plane →L[ℝ] ℝ) (u : Plane) : ℝ :=
  -q (AhlbergHoffman.A2.planeRot u) / q u

theorem abs_contactSlope_le_one (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (AhlbergHoffman.A2.planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u : Plane}
    (hu : u ∈ contactArc μ q) : |contactSlope q u| ≤ 1 := by
  have hpos := contact_value_positive μ q hu
  have hrotBound := contact_quarter_turn_bound μ hrot hq hu
  have hnum : |-q (AhlbergHoffman.A2.planeRot u)| ≤ q u := by
    simpa only [abs_neg] using hrotBound
  have hdiv : |-q (AhlbergHoffman.A2.planeRot u)| / q u ≤ 1 :=
    (div_le_iff₀ hpos).2 (by simpa using hnum)
  simpa only [contactSlope, abs_div, abs_neg, abs_of_pos hpos] using hdiv

theorem contactSlope_injective (μ : PlaneNorm) (q : Plane →L[ℝ] ℝ)
    (hq : IsSupporting μ q) {u v : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (hEq : contactSlope q u = contactSlope q v) : u = v := by
  let a := q !₂[(1 : ℝ), 0]
  let b := q !₂[0, 1]
  have hcoord (x : Plane) : q x = a * x 0 + b * x 1 := by
    simpa only [a, b] using continuousLinearMap_coordinates q x
  have hrotCoord (x : Plane) : -q (AhlbergHoffman.A2.planeRot x) =
      a * x 1 - b * x 0 := by
    rw [hcoord]
    simp only [AhlbergHoffman.A2.planeRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcoeff : 0 < a ^ 2 + b ^ 2 := by
    obtain ⟨p, hpμ, hpq, hball⟩ := hq
    have hpcoord := hcoord p
    by_contra h
    have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
    have hzero : a ^ 2 + b ^ 2 = 0 := le_antisymm (le_of_not_gt h) hnonneg
    have ha : a = 0 := by nlinarith only [sq_nonneg a, sq_nonneg b, hzero]
    have hb : b = 0 := by nlinarith only [sq_nonneg a, sq_nonneg b, hzero]
    have : q p = 0 := by rw [hcoord, ha, hb]; ring
    linarith
  have hXu' : 0 < q u := contact_value_positive μ q hu
  have hXv' : 0 < q v := contact_value_positive μ q hv
  have hcross : (-q (AhlbergHoffman.A2.planeRot u)) * q v =
      (-q (AhlbergHoffman.A2.planeRot v)) * q u := by
    dsimp [contactSlope] at hEq
    field_simp [hXu'.ne', hXv'.ne'] at hEq
    nlinarith only [hEq]
  let c := q u / q v
  have hcpos : 0 < c := div_pos hXu' hXv'
  have hX : q u = c * q v := by
    dsimp [c]
    field_simp [hXv'.ne']
  have hY : -q (AhlbergHoffman.A2.planeRot u) =
      c * (-q (AhlbergHoffman.A2.planeRot v)) := by
    dsimp [c]
    field_simp [hXv'.ne']
    nlinarith only [hcross]
  have hunitCoord (x : Plane) (hx : x ∈ contactArc μ q) :
      (q x) ^ 2 + (-q (AhlbergHoffman.A2.planeRot x)) ^ 2 = a ^ 2 + b ^ 2 := by
    have hnorm := hx.1
    have hnormsq : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have hh : ‖x‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hh
      exact hh
    rw [hcoord, hrotCoord]
    calc
      (a * x 0 + b * x 1) ^ 2 + (a * x 1 - b * x 0) ^ 2 =
          (a ^ 2 + b ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [hnormsq]; ring
  have hsquares : (a ^ 2 + b ^ 2) * c ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      (a ^ 2 + b ^ 2) * c ^ 2 = c ^ 2 * ((q v) ^ 2 +
          (-q (AhlbergHoffman.A2.planeRot v)) ^ 2) := by rw [hunitCoord v hv]; ring
      _ = (c * q v) ^ 2 + (c * (-q (AhlbergHoffman.A2.planeRot v))) ^ 2 := by ring
      _ = (q u) ^ 2 + (-q (AhlbergHoffman.A2.planeRot u)) ^ 2 := by rw [← hX, ← hY]
      _ = a ^ 2 + b ^ 2 := hunitCoord u hu
  have hc2 : c ^ 2 = 1 := by
    apply mul_left_cancel₀ hcoeff.ne'
    calc
      (a ^ 2 + b ^ 2) * c ^ 2 = a ^ 2 + b ^ 2 := hsquares
      _ = (a ^ 2 + b ^ 2) * 1 := by ring
  have hc : c = 1 := by nlinarith only [hc2, hcpos]
  have hXeq : q u = q v := by rw [hX, hc]; ring
  have hYeq : -q (AhlbergHoffman.A2.planeRot u) =
      -q (AhlbergHoffman.A2.planeRot v) := by rw [hY, hc]; ring
  have hd0 : a * (u 0 - v 0) + b * (u 1 - v 1) = 0 := by
    rw [hcoord, hcoord] at hXeq
    linarith only [hXeq]
  have hd1 : -b * (u 0 - v 0) + a * (u 1 - v 1) = 0 := by
    rw [hrotCoord, hrotCoord] at hYeq
    linarith only [hYeq]
  have hmul0 : (a ^ 2 + b ^ 2) * (u 0 - v 0) = 0 := by
    calc
      (a ^ 2 + b ^ 2) * (u 0 - v 0) =
          a * (a * (u 0 - v 0) + b * (u 1 - v 1)) -
            b * (-b * (u 0 - v 0) + a * (u 1 - v 1)) := by ring
      _ = 0 := by rw [hd0, hd1]; ring
  have hmul1 : (a ^ 2 + b ^ 2) * (u 1 - v 1) = 0 := by
    calc
      (a ^ 2 + b ^ 2) * (u 1 - v 1) =
          b * (a * (u 0 - v 0) + b * (u 1 - v 1)) +
            a * (-b * (u 0 - v 0) + a * (u 1 - v 1)) := by ring
      _ = 0 := by rw [hd0, hd1]; ring
  have hu0 : u 0 = v 0 := by
    rcases (mul_eq_zero.mp hmul0) with h | h
    · exact (hcoeff.ne' h).elim
    · linarith
  have hu1 : u 1 = v 1 := by
    rcases (mul_eq_zero.mp hmul1) with h | h
    · exact (hcoeff.ne' h).elim
    · linarith
  ext i
  fin_cases i
  · exact hu0
  · exact hu1

end AhlbergHoffman.A2.PartB.Late
