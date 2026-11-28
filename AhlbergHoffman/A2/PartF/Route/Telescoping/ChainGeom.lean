/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicOrder
public import AhlbergHoffman.A2.PartC.Barrier.Support

/-!
# Contact directions of the slopes of a rational bin (planar convex geometry)

For `α, ρ ∈ J` with `r(α) < r(ρ)`, a contact direction `d` of `α` is counterclockwise of every contact direction
`u` of `ρ` (contact directions move counterclockwise as `r` decreases); it is strictly so when `S_ρ = {u}` and
`I_{p_ρ} = {ρ}`, since a common contact direction would put `α` in `I_{p_ρ}`. All contact directions of the chart
have positive vertical coordinate (C1), so the sign of `det(u, d)` is the cyclic order.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open PartA

namespace TelescopingAux

/-- Weak form: `r(α) < r(ρ)` and contact directions `d` of `α`, `u` of `ρ` in the upper half plane give
`det(u, d) ≥ 0`. -/
theorem contact_det_nonneg_of_r_lt {μ : PlaneNorm} {α ρ : Slope} (hα : IsSupporting μ α)
    (hρ : IsSupporting μ ρ) {d u : Plane} (hd : d ∈ contactArc μ α) (hu : u ∈ contactArc μ ρ)
    (hd1 : 0 < d 1) (hu1 : 0 < u 1) (hr : Chart.r α < Chart.r ρ) :
    0 ≤ u 0 * d 1 - u 1 * d 0 := by
  have h1 : α u ≤ ρ u := by
    have h := Convex.IsSupporting.le μ.2 hα u
    rw [hu.2] at h
    exact h
  have h2 : ρ d ≤ α d := by
    have h := Convex.IsSupporting.le μ.2 hρ d
    rw [hd.2] at h
    exact h
  rw [functional_apply_eq_slopeNormal α u, functional_apply_eq_slopeNormal ρ u] at h1
  rw [functional_apply_eq_slopeNormal α d, functional_apply_eq_slopeNormal ρ d] at h2
  have hr' : (slopeNormal α).re < (slopeNormal ρ).re := hr
  have key : ((slopeNormal ρ).re - (slopeNormal α).re) * (u 0 * d 1 - u 1 * d 0) =
      d 1 * (((slopeNormal ρ).re * u 0 + (slopeNormal ρ).im * u 1) -
        ((slopeNormal α).re * u 0 + (slopeNormal α).im * u 1)) -
      u 1 * (((slopeNormal ρ).re * d 0 + (slopeNormal ρ).im * d 1) -
        ((slopeNormal α).re * d 0 + (slopeNormal α).im * d 1)) := by
    ring
  have hprod : 0 ≤ ((slopeNormal ρ).re - (slopeNormal α).re) * (u 0 * d 1 - u 1 * d 0) := by
    rw [key]
    have e1 := mul_nonneg hd1.le (sub_nonneg.2 h1)
    have e2 := mul_nonneg hu1.le (sub_nonneg.2 h2)
    linarith
  exact nonneg_of_mul_nonneg_right hprod (sub_pos.2 hr')

/-- Two unit vectors in the open upper half plane with `det(u, d) = 0` coincide. -/
theorem eq_of_det_eq_zero_of_pos {u d : Plane} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (hu1 : 0 < u 1)
    (hd1 : 0 < d 1) (hdet : u 0 * d 1 - u 1 * d 0 = 0) : d = u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := Convex.norm_sq_eq u
    rw [hu] at h
    linarith
  have hd' : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    have h := Convex.norm_sq_eq d
    rw [hd] at h
    linarith
  set s := u 0 * d 0 + u 1 * d 1 with hs
  have e0 : d 0 = u 0 * s := by
    have : d 0 = d 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu']; ring
    rw [this, hs]
    linear_combination (u 1) * (-hdet)
  have e1 : d 1 = u 1 * s := by
    have : d 1 = d 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu']; ring
    rw [this, hs]
    linear_combination (u 0) * hdet
  have hs1 : s = 1 := by
    have hsq : s ^ 2 = 1 := by
      have : d 0 ^ 2 + d 1 ^ 2 = s ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
        rw [e0, e1]; ring
      rw [hu'] at this
      linarith
    have hspos : 0 < s := by
      by_contra hneg
      push Not at hneg
      have : u 1 * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu1.le hneg
      linarith
    nlinarith
  rw [Convex.eq_iff]
  constructor
  · rw [e0, hs1, mul_one]
  · rw [e1, hs1, mul_one]

/-- A supporting functional sharing the contact direction of a smooth slope `ρ` (`I_{p_ρ} = {ρ}`) is `ρ`. -/
theorem eq_of_contact_smooth {μ : PlaneNorm} {α ρ : Slope} {u : Plane} (hα : IsSupporting μ α)
    (hu : ‖u‖ = 1) (hsupp : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ}) (hαu : u ∈ contactArc μ α) : α = ρ := by
  have h := (PartC.Barrier.mem_contactArc_iff_mem_supportSet hα hu).1 hαu
  rw [hsupp] at h
  exact h

/-- A contact direction `d` of `α` with `r(α) < r(ρ)` is strictly counterclockwise of the contact direction `u`
of the smooth slope `ρ`. -/
theorem contact_det_pos_of_r_lt {μ : PlaneNorm} {α ρ : Slope} (hα : IsSupporting μ α)
    (hρ : IsSupporting μ ρ) {d u : Plane} (hd : d ∈ contactArc μ α) (hu : u ∈ contactArc μ ρ)
    (hd1 : 0 < d 1) (hu1 : 0 < u 1) (hsupp : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ})
    (hr : Chart.r α < Chart.r ρ) : 0 < u 0 * d 1 - u 1 * d 0 := by
  rcases (contact_det_nonneg_of_r_lt hα hρ hd hu hd1 hu1 hr).lt_or_eq with h | h
  · exact h
  · exfalso
    have hdu := eq_of_det_eq_zero_of_pos hu.1 hd.1 hu1 hd1 h.symm
    rw [hdu] at hd
    have hαρ := eq_of_contact_smooth hα hu.1 hsupp hd
    rw [hαρ] at hr
    exact lt_irrefl _ hr

/-- A contact direction `d` of `β` with `r(ρ) < r(β)` is strictly clockwise of the contact direction `u` of the
smooth slope `ρ`. -/
theorem contact_det_neg_of_lt_r {μ : PlaneNorm} {ρ β : Slope} (hρ : IsSupporting μ ρ)
    (hβ : IsSupporting μ β) {d u : Plane} (hd : d ∈ contactArc μ β) (hu : u ∈ contactArc μ ρ)
    (hd1 : 0 < d 1) (hu1 : 0 < u 1) (hsupp : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ})
    (hr : Chart.r ρ < Chart.r β) : u 0 * d 1 - u 1 * d 0 < 0 := by
  have h := contact_det_nonneg_of_r_lt hρ hβ hu hd hu1 hd1 hr
  rcases h.lt_or_eq with h | h
  · linarith
  · exfalso
    have hdu := eq_of_det_eq_zero_of_pos hu.1 hd.1 hu1 hd1 (by linarith)
    rw [hdu] at hd
    have hβρ := eq_of_contact_smooth hβ hu.1 hsupp hd
    rw [hβρ] at hr
    exact lt_irrefl _ hr

end TelescopingAux

end AhlbergHoffman.A2.PartF
