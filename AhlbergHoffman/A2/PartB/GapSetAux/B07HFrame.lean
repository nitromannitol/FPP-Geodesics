/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07HAngle
public import AhlbergHoffman.A2.PartB.LateAux.Frame.Rotation
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# The frame of a gap (B07H)

A rotation `A` with `Im (toC (A u)) = -a u / κ`, in which the contact arcs of `a`, `b` and `-a` stay
away from west and those of `a`, `b` lie in a half-plane.
-/

@[expose] public section

open Complex Real AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB AhlbergHoffman.A2.PartB.Late

namespace AhlbergHoffman.A2.PartB.B07H

/-- Cross product of the normals. -/
noncomputable def crossN (a r : Plane →L[ℝ] ℝ) : ℝ :=
  (PartA.slopeNormal a).re * (PartA.slopeNormal r).im - (PartA.slopeNormal a).im * (PartA.slopeNormal r).re

/-- Dot product of the normals. -/
noncomputable def dotN (a r : Plane →L[ℝ] ℝ) : ℝ :=
  (PartA.slopeNormal a).re * (PartA.slopeNormal r).re + (PartA.slopeNormal a).im * (PartA.slopeNormal r).im

theorem exists_frame (a : Plane →L[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ), LinearMap.det A.toLinearMap = 1 ∧ 0 < κ ∧
      (∀ u, (A u) 1 = - a u / κ) ∧
      ∀ (r : Plane →L[ℝ] ℝ) (u : Plane),
        r u = (crossN a r * (A u) 0 - dotN a r * (A u) 1) / κ := by
  set a0 := (PartA.slopeNormal a).re with ha0
  set a1 := (PartA.slopeNormal a).im with ha1
  have hne : 0 < a0 ^ 2 + a1 ^ 2 := by
    by_contra h
    have h0 : a0 = 0 := sq_eq_zero_iff.mp
      (by linarith only [not_lt.mp h, sq_nonneg a0, sq_nonneg a1])
    have h1 : a1 = 0 := sq_eq_zero_iff.mp
      (by linarith only [not_lt.mp h, sq_nonneg a0, sq_nonneg a1])
    apply ha
    ext u
    rw [PartA.functional_apply_eq_slopeNormal a u]
    simp [← ha0, ← ha1, h0, h1]
  set κ := Real.sqrt (a0 ^ 2 + a1 ^ 2) with hκ
  have hκpos : 0 < κ := Real.sqrt_pos.mpr hne
  have hκsq : κ ^ 2 = a0 ^ 2 + a1 ^ 2 := Real.sq_sqrt hne.le
  have hunit : (-a1 / κ) ^ 2 + (a0 / κ) ^ 2 = 1 := by
    field_simp; linarith only [hκsq]
  refine ⟨frameRotation (-a1 / κ) (a0 / κ) hunit, κ, frameRotation_det _ _ _, hκpos, ?_, ?_⟩
  · intro u
    rw [PartA.functional_apply_eq_slopeNormal a u]
    simp only [frameRotation_apply]
    simp
    field_simp
    ring
  · intro r u
    rw [PartA.functional_apply_eq_slopeNormal r u]
    simp only [frameRotation_apply, crossN, dotN]
    simp
    field_simp
    have e0 : (PartA.slopeNormal a).re = a0 := rfl
    have e1 : (PartA.slopeNormal a).im = a1 := rfl
    rw [e0, e1, hκsq]
    ring


theorem coord_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this

theorem frame_props (μ : PlaneNorm) {a b rE : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a)
    (hb : IsSupporting μ b) (hrE : ∀ x, rE x = - a x) (hD : 0 < crossN a b) :
    ∃ (A : Plane ≃ₗᵢ[ℝ] Plane) (τ₂ s : ℝ), LinearMap.det A.toLinearMap = 1 ∧ 0 < τ₂ ∧
      (∀ u ∈ contactArc μ a ∪ contactArc μ b ∪ contactArc μ rE, ¬ InWestCone A τ₂ u) ∧
      (∀ u ∈ contactArc μ a, (toC (A u)).im < 0) ∧
      (∀ u ∈ contactArc μ rE, 0 ≤ (toC (A u)).im) ∧
      (∀ u ∈ contactArc μ a ∪ contactArc μ b,
        s ≤ (toC (A u)).arg ∧ (toC (A u)).arg ≤ s + π) := by
  have hμ : ∀ x, μ.1 x = 0 → x = 0 := μ.2
  obtain ⟨A, κ, hdet, hκ, hη, hr⟩ := exists_frame a (AhlbergHoffman.Convex.IsSupporting.ne_zero ha)
  obtain ⟨m, hm, hmn⟩ := AhlbergHoffman.Convex.exists_pos_mul_norm_le hμ
  set D := crossN a b with hDdef
  set Q := dotN a b with hQdef
  have hτ : 0 < min (m / κ) (D / (|Q| + 1)) := lt_min (by positivity) (by positivity)
  have hle : ∀ (r : Plane →L[ℝ] ℝ), IsSupporting μ r → ∀ x, r x ≤ μ.1 x :=
    fun r hr x => AhlbergHoffman.Convex.IsSupporting.le hμ hr x
  have hneg : ∀ (r : Plane →L[ℝ] ℝ), IsSupporting μ r → ∀ x, - μ.1 x ≤ r x := by
    intro r hr x
    have := hle r hr (-x)
    rw [map_neg, map_neg_eq_map] at this
    linarith
  have hξ : ∀ u : Plane, ‖u‖ = 1 → |(A u) 0| ≤ 1 := fun u hu => by
    have := coord_le_norm (A u) 0
    rwa [A.norm_map, hu] at this
  have mu_ge : ∀ u : Plane, ‖u‖ = 1 → m ≤ μ.1 u := fun u hu => by
    have := hmn u; rwa [hu, mul_one] at this
  refine ⟨A, min (m / κ) (D / (|Q| + 1)), (Complex.arg ⟨D, -(κ ^ 2 + Q)⟩) - π / 2, hdet, hτ,
    ?_, ?_, ?_, ?_⟩
  · intro u hu hcone
    unfold InWestCone at hcone
    have h1 := min_le_left (m / κ) (D / (|Q| + 1))
    have h2 := min_le_right (m / κ) (D / (|Q| + 1))
    set τ := min (m / κ) (D / (|Q| + 1))
    have hnorm : ‖u‖ = 1 := by
      rcases hu with (hu | hu) | hu <;> exact hu.1
    have hx := hξ u hnorm
    have hmu := mu_ge u hnorm
    rcases hu with (hu | hu) | hu
    · have hau : a u = μ.1 u := hu.2.symm
      have : |(A u) 1| ≥ m / κ := by
        rw [hη u, abs_div, abs_neg, abs_of_pos hκ]
        have : m ≤ |a u| := by rw [hau]; exact hmu.trans (le_abs_self _)
        exact div_le_div_of_nonneg_right this hκ.le
      linarith only [hcone, this, h1,
        mul_nonneg hτ.le (by linarith only [(abs_le.mp hx).1] : (0 : ℝ) ≤ (A u) 0 + 1)]
    · have hbu : b u = μ.1 u := hu.2.symm
      have hform := hr b u
      rw [hbu] at hform
      rcases le_or_gt 0 ((A u) 0) with hx0 | hx0
      · linarith only [hcone, abs_nonneg ((A u) 1), mul_nonneg hτ.le hx0]
      · have hk : κ * m ≤ D * (A u) 0 - Q * (A u) 1 := by
          have : κ * μ.1 u = D * (A u) 0 - Q * (A u) 1 := by
            field_simp at hform; linarith
          linarith only [this, mul_le_mul_of_nonneg_left hmu hκ.le]
        have h3 : D * (-(A u) 0) ≤ |Q| * |(A u) 1| := by
          have := neg_abs_le (Q * (A u) 1)
          rw [abs_mul] at this
          linarith only [hk, this, mul_pos hκ hm]
        have h4 : D / (|Q| + 1) * (-(A u) 0) ≤ |(A u) 1| := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith only [h3, abs_nonneg ((A u) 1)]
        have h5 : τ * (-(A u) 0) ≤ D / (|Q| + 1) * (-(A u) 0) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        linarith
    · have hru : rE u = μ.1 u := hu.2.symm
      rw [hrE] at hru
      have : |(A u) 1| ≥ m / κ := by
        rw [hη u, abs_div, abs_neg, abs_of_pos hκ]
        have : m ≤ |a u| := by
          have : -a u = μ.1 u := hru
          rw [← abs_neg, this, abs_of_nonneg ((apply_nonneg _ _))]; exact hmu
        exact div_le_div_of_nonneg_right this hκ.le
      linarith only [hcone, this, h1,
        mul_nonneg hτ.le (by linarith only [(abs_le.mp hx).1] : (0 : ℝ) ≤ (A u) 0 + 1)]
  · intro u hu
    have hmu := mu_ge u hu.1
    show (A u) 1 < 0
    rw [hη u]
    have : a u = μ.1 u := hu.2.symm
    have : 0 < a u := by linarith
    have : 0 < a u / κ := by positivity
    linarith [neg_div κ (a u)]
  · intro u hu
    show 0 ≤ (A u) 1
    rw [hη u]
    have : -a u = μ.1 u := by rw [← hrE]; exact hu.2.symm
    have h0 : 0 ≤ μ.1 u := apply_nonneg _ _
    exact div_nonneg (by linarith) hκ.le
  · intro u hu
    have hnorm : ‖u‖ = 1 := by rcases hu with hu | hu <;> exact hu.1
    have hsum : 0 ≤ a u + b u := by
      rcases hu with hu | hu
      · have := hneg b hb u; have := hu.2; linarith
      · have := hneg a ha u; have := hu.2; linarith
    have hform := hr b u
    have hform' : κ * b u = D * (A u) 0 - Q * (A u) 1 := by
      field_simp at hform; linarith
    have hau : κ * (a u) = - κ ^ 2 * (A u) 1 := by
      have := hη u; field_simp at this; linear_combination κ * this
    have hnz : (toC (A u)) ≠ 0 := by
      intro h0
      have : ‖A u‖ = 0 := by
        have h1 : (A u) 0 = 0 := by simpa [toC] using congrArg Complex.re h0
        have h2 : (A u) 1 = 0 := by simpa [toC] using congrArg Complex.im h0
        have : A u = 0 := by ext i; fin_cases i <;> simp [h1, h2]
        simp [this]
      rw [A.norm_map, hnorm] at this; norm_num at this
    have hnre : 0 < (⟨D, -(κ ^ 2 + Q)⟩ : ℂ).re := hD
    have := arg_window hnre hnz (by
      simp only [toC]
      linarith only [hform', hau, mul_nonneg hκ.le hsum])
    constructor <;> linarith [this.1, this.2]

end AhlbergHoffman.A2.PartB.B07H
