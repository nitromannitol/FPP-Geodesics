/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Cone
public import AhlbergHoffman.A2.PartB.LateAux.Frame.Extrema
import Mathlib.Tactic.Linarith

/-!
# Contact directions across a sector

Directions between two contacts are positive combinations and remain contacts
when they have Euclidean unit length.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem contact_combo_of_slope_between (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {u v w : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (hw : w ∈ contactArc μ q)
    (huv : contactSlope q u < contactSlope q v)
    (huw : contactSlope q u ≤ contactSlope q w)
    (hwv : contactSlope q w ≤ contactSlope q v) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ w = α • u + β • v := by
  have hd : 0 < planeDet u v := contactSlope_det_pos_of_lt μ hq hu hv huv
  have hαnum : 0 ≤ planeDet w v := contactSlope_det_nonneg_of_le μ hq hw hv hwv
  have hβnum : 0 ≤ planeDet u w := contactSlope_det_nonneg_of_le μ hq hu hw huw
  let α := planeDet w v / planeDet u v
  let β := planeDet u w / planeDet u v
  have hα : 0 ≤ α := by dsimp [α]; exact div_nonneg hαnum hd.le
  have hβ : 0 ≤ β := by dsimp [β]; exact div_nonneg hβnum hd.le
  have hdecomp := plane_decompose_of_det_ne (u := u) (v := v) (w := w) hd.ne'
  have hsum : 0 < α + β := by
    have hsum_nonneg : 0 ≤ α + β := add_nonneg hα hβ
    by_contra hnot
    have hzero : α + β = 0 := le_antisymm (le_of_not_gt hnot) hsum_nonneg
    have hαzero : α = 0 := by nlinarith
    have hβzero : β = 0 := by nlinarith
    have hwzero : w = 0 := by
      rw [hdecomp]
      simp [α, β, hαzero, hβzero]
    have hwnorm := hw.1
    rw [hwzero, norm_zero] at hwnorm
    norm_num at hwnorm
  refine ⟨α, β, hα, hβ, hsum, ?_⟩
  simpa [α, β] using hdecomp

theorem contact_functional_of_nonnegative_combo (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    μ.1 (α • u + β • v) = q (α • u + β • v) := by
  have htriangle := map_add_le_add μ.1 (α • u) (β • v)
  simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hα,
    abs_of_nonneg hβ, hu.2, hv.2] at htriangle
  have hqle := supporting_functional_le μ q hq (α • u + β • v)
  have hqcalc : q (α • u + β • v) = α * q u + β * q v := by
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  rw [hqcalc]
  exact le_antisymm (by simpa using htriangle) (by rw [← hqcalc]; exact hqle)

theorem contactArc_of_nonnegative_combo (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {u v p : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : p = α • u + β • v) (hnorm : ‖p‖ = 1) : p ∈ contactArc μ q := by
  refine ⟨hnorm, ?_⟩
  rw [hp]
  exact contact_functional_of_nonnegative_combo μ hq hu hv hα hβ


theorem contactSlope_endpoints_of_orthogonal (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q) {u v : Plane}
    (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (horder : contactSlope q u ≤ contactSlope q v)
    (horth : planeDot u v = 0) :
    contactSlope q u = -1 ∧ contactSlope q v = 1 := by
  have hqu := contact_value_positive μ q hu
  have hqv := contact_value_positive μ q hv
  have hsu := abs_contactSlope_le_one μ hrot hq hu
  have hsv := abs_contactSlope_le_one μ hrot hq hv
  have hform := contactSlope_dot_formula q hqu.ne' hqv.ne'
  have hprodEq : contactSlope q u * contactSlope q v = -1 := by
    rw [horth] at hform
    have hzero : q u * q v * (1 + contactSlope q u * contactSlope q v) = 0 := by
      linarith
    have hqprod : q u * q v ≠ 0 := (mul_ne_zero hqu.ne' hqv.ne')
    have hfac : 1 + contactSlope q u * contactSlope q v = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hqprod
    linarith
  have hsuBounds := abs_le.mp hsu
  have hsvBounds := abs_le.mp hsv
  have hsuNeg : contactSlope q u < 0 := by
    by_contra h
    have huNonneg : 0 ≤ contactSlope q u := le_of_not_gt h
    have hvNonneg : 0 ≤ contactSlope q v := le_trans huNonneg horder
    have hnonneg := mul_nonneg huNonneg hvNonneg
    linarith
  have hsvPos : 0 < contactSlope q v := by
    by_contra h
    have huNonpos : contactSlope q u ≤ 0 := le_of_lt hsuNeg
    have hvNonpos : contactSlope q v ≤ 0 := le_of_not_gt h
    have hnonneg := mul_nonneg_of_nonpos_of_nonpos huNonpos hvNonpos
    linarith
  let x := -contactSlope q u
  have hxpos : 0 < x := by dsimp [x]; linarith
  have hxle : x ≤ 1 := by dsimp [x]; linarith [hsuBounds.1]
  have hxy : x * contactSlope q v = 1 := by
    dsimp [x]
    nlinarith [hprodEq]
  have hxyLe : 1 ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left hsvBounds.2 hxpos.le
    rw [hxy] at hmul
    simpa using hmul
  have hx : x = 1 := le_antisymm hxle hxyLe
  have hsuEq : contactSlope q u = -1 := by dsimp [x] at hx; linarith
  have hsvEq : contactSlope q v = 1 := by rw [← hx] at hxy; nlinarith
  exact ⟨hsuEq, hsvEq⟩

theorem orthogonal_unit_quadrant_axes {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu0 : 0 ≤ u 0) (hu1 : u 1 ≤ 0)
    (hv0 : 0 ≤ v 0) (hv1 : v 1 ≤ 0)
    (horth : planeDot u v = 0) :
    (u = !₂[(1 : ℝ), 0] ∧ v = !₂[0, -1]) ∨
      (u = !₂[0, -1] ∧ v = !₂[(1 : ℝ), 0]) := by
  have huSq := plane_norm_sq_coords u
  have hvSq := plane_norm_sq_coords v
  rw [hu] at huSq
  norm_num at huSq
  rw [hv] at hvSq
  norm_num at hvSq
  have hprod₀ : 0 ≤ u 0 * v 0 := mul_nonneg hu0 hv0
  have hprod₁ : 0 ≤ u 1 * v 1 := mul_nonneg_of_nonpos_of_nonpos hu1 hv1
  have hu0v0 : u 0 * v 0 = 0 := by
    dsimp [planeDot] at horth
    nlinarith only [horth, hprod₀, hprod₁]
  have hu1v1 : u 1 * v 1 = 0 := by
    dsimp [planeDot] at horth
    nlinarith only [horth, hprod₀, hprod₁]
  rcases mul_eq_zero.mp hu0v0 with hu0z | hv0z
  · have hu1sq : u 1 ^ 2 = 1 := by nlinarith only [huSq, hu0z]
    have hu1eq : u 1 = -1 := by nlinarith [sq_nonneg (u 1 + 1)]
    have hv1z : v 1 = 0 := by
      rcases mul_eq_zero.mp hu1v1 with h | h
      · linarith
      · exact h
    have hv0sq : v 0 ^ 2 = 1 := by nlinarith only [hvSq, hv1z]
    have hv0eq : v 0 = 1 := by nlinarith [sq_nonneg (v 0 - 1)]
    right
    constructor
    · ext i
      fin_cases i <;> simp [hu0z, hu1eq]
    · ext i
      fin_cases i <;> simp [hv0eq, hv1z]
  · have hv1sq : v 1 ^ 2 = 1 := by nlinarith only [hvSq, hv0z]
    have hv1eq : v 1 = -1 := by nlinarith [sq_nonneg (v 1 + 1)]
    have hu1z : u 1 = 0 := by
      rcases mul_eq_zero.mp hu1v1 with h | h
      · exact h
      · linarith
    have hu0sq : u 0 ^ 2 = 1 := by nlinarith only [huSq, hu1z]
    have hu0eq : u 0 = 1 := by nlinarith [sq_nonneg (u 0 - 1)]
    left
    constructor
    · ext i
      fin_cases i <;> simp [hu0eq, hu1z]
    · ext i
      fin_cases i <;> simp [hv0z, hv1eq]

end AhlbergHoffman.A2.PartB.Late
