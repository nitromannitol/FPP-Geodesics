/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Singleton
import Mathlib.Tactic.Linarith

/-!
# The full-width contact case

Orthogonal extreme contact directions force the entire quarter-circle of
contacts and determine the norm as a rotated multiple of the one-norm.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman Set

def planeE₁ : Plane := !₂[(1 : ℝ), 0]
def planeE₂ : Plane := !₂[0, (1 : ℝ)]

theorem planeE₂_neg : -planeE₂ = !₂[(0 : ℝ), (-1 : ℝ)] := by
  ext i
  fin_cases i <;> simp [planeE₂]

theorem plane_basis_expansion (x : Plane) :
    x = x 0 • planeE₁ + x 1 • planeE₂ := by
  ext i
  fin_cases i <;> simp [planeE₁, planeE₂]

theorem frame_symm_commute_planeRot (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hcomm : ∀ x, A (planeRot x) = planeRot (A x)) (x : Plane) :
    A.symm (planeRot x) = planeRot (A.symm x) := by
  apply A.injective
  calc
    A (A.symm (planeRot x)) = planeRot x := A.apply_symm_apply _
    _ = planeRot (A (A.symm x)) := by rw [A.apply_symm_apply]
    _ = A (planeRot (A.symm x)) := (hcomm _).symm

theorem frame_axes_are_contacts (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} {A : Plane ≃ₗᵢ[ℝ] Plane}
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (huq : 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hvq : 0 ≤ (A v) 0 ∧ (A v) 1 ≤ 0)
    (horth : planeDot u v = 0) (hdotPres : ∀ x y, planeDot (A x) (A y) = planeDot x y) :
    ((A.symm planeE₁ ∈ contactArc μ q) ∧
      (A.symm (-planeE₂) ∈ contactArc μ q)) := by
  have hAu : ‖A u‖ = 1 := (A.norm_map u).trans hu.1
  have hAv : ‖A v‖ = 1 := (A.norm_map v).trans hv.1
  have hAxes := orthogonal_unit_quadrant_axes hAu hAv huq.1 huq.2 hvq.1 hvq.2
    ((hdotPres u v).trans horth)
  rcases hAxes with ⟨huAxis, hvAxis⟩ | ⟨huAxis, hvAxis⟩
  · constructor
    · have : A.symm planeE₁ = u := by
        calc
          A.symm planeE₁ = A.symm (A u) := by
            congr 1
            simpa [planeE₁] using huAxis.symm
          _ = u := A.symm_apply_apply u
      simpa [this] using hu
    · have : A.symm (-planeE₂) = v := by
        calc
          A.symm (-planeE₂) = A.symm (A v) := by
            congr 1
            rw [planeE₂_neg]
            exact hvAxis.symm
          _ = v := A.symm_apply_apply v
      simpa [this] using hv
  · constructor
    · have : A.symm planeE₁ = v := by
        calc
          A.symm planeE₁ = A.symm (A v) := by
            congr 1
            simpa [planeE₁] using hvAxis.symm
          _ = v := A.symm_apply_apply v
      simpa [this] using hv
    · have : A.symm (-planeE₂) = u := by
        calc
          A.symm (-planeE₂) = A.symm (A u) := by
            congr 1
            rw [planeE₂_neg]
            exact huAxis.symm
          _ = u := A.symm_apply_apply u
      simpa [this] using hu

theorem frame_quadrant_unit_mem_contact (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {A : Plane ≃ₗᵢ[ℝ] Plane}
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (huq : 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hvq : 0 ≤ (A v) 0 ∧ (A v) 1 ≤ 0)
    (horth : planeDot u v = 0)
    (hdotPres : ∀ x y, planeDot (A x) (A y) = planeDot x y)
    {p : Plane} (hp : ‖p‖ = 1)
    (hpq : 0 ≤ (A p) 0 ∧ (A p) 1 ≤ 0) : p ∈ contactArc μ q := by
  have hAu : ‖A u‖ = 1 := (A.norm_map u).trans hu.1
  have hAv : ‖A v‖ = 1 := (A.norm_map v).trans hv.1
  have hAxes := orthogonal_unit_quadrant_axes hAu hAv huq.1 huq.2 hvq.1 hvq.2
    ((hdotPres u v).trans horth)
  rcases hAxes with ⟨huAxis, hvAxis⟩ | ⟨huAxis, hvAxis⟩
  · let α := (A p) 0
    let β := -(A p) 1
    have hα : 0 ≤ α := hpq.1
    have hβ : 0 ≤ β := by dsimp [β]; exact neg_nonneg.mpr hpq.2
    have hAcombo : A p = α • A u + β • A v := by
      rw [huAxis, hvAxis]
      ext i
      fin_cases i <;> simp [α, β, PiLp.smul_apply, smul_eq_mul]
    have hAcombo' : A p = A (α • u + β • v) := by
      rw [map_add, map_smul, map_smul]
      exact hAcombo
    have hcombo : p = α • u + β • v := A.injective hAcombo' 
    exact contactArc_of_nonnegative_combo μ hq hu hv hα hβ hcombo hp
  · let α := -(A p) 1
    let β := (A p) 0
    have hα : 0 ≤ α := by dsimp [α]; exact neg_nonneg.mpr hpq.2
    have hβ : 0 ≤ β := hpq.1
    have hAcombo : A p = α • A u + β • A v := by
      rw [huAxis, hvAxis]
      ext i
      fin_cases i <;> simp [α, β, PiLp.smul_apply, smul_eq_mul]
    have hAcombo' : A p = A (α • u + β • v) := by
      rw [map_add, map_smul, map_smul]
      exact hAcombo
    have hcombo : p = α • u + β • v := A.injective hAcombo' 
    exact contactArc_of_nonnegative_combo μ hq hu hv hα hβ hcombo hp

theorem contact_quadrant_eq_of_full_slope_range (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {K : Set Plane} (hsub : K ⊆ contactArc μ q)
    {A : Plane ≃ₗᵢ[ℝ] Plane}
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (huq : 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hvq : 0 ≤ (A v) 0 ∧ (A v) 1 ≤ 0)
    (horth : planeDot u v = 0)
    (hdotPres : ∀ x y, planeDot (A x) (A y) = planeDot x y)
    (hKquad : ∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0)
    (hrange : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ w ∈ K, contactSlope q w = t) :
    K = {p : Plane | ‖p‖ = 1 ∧ 0 ≤ (A p) 0 ∧ (A p) 1 ≤ 0} := by
  ext p
  constructor
  · intro hp
    exact ⟨(hsub hp).1, (hKquad p hp).1, (hKquad p hp).2⟩
  · rintro ⟨hp, hp0, hp1⟩
    have hpc : p ∈ contactArc μ q := frame_quadrant_unit_mem_contact μ hq hu hv
      huq hvq horth hdotPres hp ⟨hp0, hp1⟩
    have hps := abs_contactSlope_le_one μ hrot hq hpc
    have hpbounds := abs_le.mp hps
    have hwrange := hrange (contactSlope q p) ⟨hpbounds.1, hpbounds.2⟩
    rcases hwrange with ⟨w, hw, hwp⟩
    have hpw : p = w := contactSlope_injective μ q hq hpc (hsub hw) hwp.symm
    rw [hpw]
    exact hw

theorem q_in_frame_coordinates (q : Plane →L[ℝ] ℝ)
    {A : Plane ≃ₗᵢ[ℝ] Plane} {a : ℝ}
    (ha : q (A.symm planeE₁) = a)
    (hb : q (A.symm planeE₂) = -a) (x : Plane) :
    q (A.symm x) = a * x 0 - a * x 1 := by
  have hx := plane_basis_expansion x
  calc
    q (A.symm x) = q (A.symm (x 0 • planeE₁ + x 1 • planeE₂)) :=
      congrArg (fun y : Plane => q (A.symm y)) hx
    _ = x 0 * q (A.symm planeE₁) + x 1 * q (A.symm planeE₂) := by
      simp only [map_add, map_smul, smul_eq_mul]
    _ = a * x 0 - a * x 1 := by rw [ha, hb]; ring

theorem rotated_diamond_norm (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hcomm : ∀ x, A (planeRot x) = planeRot (A x))
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (huq : 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hvq : 0 ≤ (A v) 0 ∧ (A v) 1 ≤ 0)
    (horth : planeDot u v = 0)
    (hdotPres : ∀ x y, planeDot (A x) (A y) = planeDot x y) :
    ∃ a : ℝ, 0 < a ∧ ∀ p : Plane,
      μ.1 p = a * (|(A p) 0| + |(A p) 1|) := by
  have hAxes := frame_axes_are_contacts μ hu hv huq hvq horth hdotPres
  let r₁ := A.symm planeE₁
  let r₂ := A.symm (-planeE₂)
  have hr₁ : r₁ ∈ contactArc μ q := hAxes.1
  have hr₂ : r₂ ∈ contactArc μ q := hAxes.2
  let a := q r₁
  have ha : 0 < a := contact_value_positive μ q hr₁
  have hr₂μ : μ.1 r₂ = a := by
    have hrel : r₂ = -planeRot r₁ := by
      apply A.injective
      calc
        A r₂ = -planeE₂ := A.apply_symm_apply _
        _ = -planeRot planeE₁ := by simp [planeE₁, planeE₂, planeRot]
        _ = A (-planeRot r₁) := by rw [map_neg, hcomm, A.apply_symm_apply]
    calc
      μ.1 r₂ = μ.1 (-planeRot r₁) := congrArg μ.1 hrel
      _ = μ.1 (planeRot r₁) := by simp
      _ = μ.1 r₁ := hrot r₁
      _ = a := by simpa [a] using hr₁.2
  have hr₂q : q r₂ = a := hr₂.2.symm.trans hr₂μ
  have hqE₁ : q (A.symm planeE₁) = a := by rfl
  have hqE₂ : q (A.symm planeE₂) = -a := by
    have hrel : A.symm planeE₂ = -r₂ := by
      apply A.injective
      calc
        A (A.symm planeE₂) = planeE₂ := A.apply_symm_apply _
        _ = -(-planeE₂) := by simp
        _ = A (-r₂) := by dsimp [r₂]; rw [map_neg, A.apply_symm_apply]
    rw [hrel, map_neg, hr₂q]
  have hqcoord := q_in_frame_coordinates q hqE₁ hqE₂
  have hQ4 (x : Plane) (hx0 : 0 ≤ x 0) (hx1 : x 1 ≤ 0) :
      μ.1 (A.symm x) = a * (|x 0| + |x 1|) := by
    have hx : x = x 0 • planeE₁ + (-x 1) • (-planeE₂) := by
      ext i
      fin_cases i <;> simp [planeE₁, planeE₂, PiLp.smul_apply, smul_eq_mul]
    have hpdecomp : A.symm x = x 0 • r₁ + (-x 1) • r₂ := by
      calc
        A.symm x = A.symm (x 0 • planeE₁ + (-x 1) • (-planeE₂)) :=
          congrArg A.symm hx
        _ = x 0 • A.symm planeE₁ + (-x 1) • A.symm (-planeE₂) := by
          simp only [map_add, map_smul]
        _ = x 0 • r₁ + (-x 1) • r₂ := rfl
    have hμq := contact_functional_of_nonnegative_combo μ hq hr₁ hr₂ hx0
      (neg_nonneg.mpr hx1)
    calc
      μ.1 (A.symm x) = q (A.symm x) := by rw [hpdecomp]; exact hμq
      _ = a * x 0 - a * x 1 := hqcoord x
      _ = a * (|x 0| + |x 1|) := by rw [abs_of_nonneg hx0, abs_of_nonpos hx1]; ring
  have hframeSymm (x : Plane) : μ.1 (A.symm (planeRot x)) = μ.1 (A.symm x) := by
    rw [frame_symm_commute_planeRot A hcomm, hrot]
  have hL1rot (x : Plane) :
      |(planeRot x) 0| + |(planeRot x) 1| = |x 0| + |x 1| := by
    simp [planeRot, abs_neg, add_comm]
  have hFormula (x : Plane) : μ.1 (A.symm x) = a * (|x 0| + |x 1|) := by
    by_cases hx0 : 0 ≤ x 0
    · by_cases hx1 : x 1 ≤ 0
      · exact hQ4 x hx0 hx1
      · have hx1pos : 0 < x 1 := lt_of_not_ge hx1
        let z := planeRot (planeRot (planeRot x))
        have hz0 : 0 ≤ z 0 := by dsimp [z]; simp [planeRot]; exact le_of_lt hx1pos
        have hz1 : z 1 ≤ 0 := by dsimp [z]; simp [planeRot]; linarith
        have hsym : μ.1 (A.symm z) = μ.1 (A.symm x) := by
          dsimp [z]
          rw [hframeSymm, hframeSymm, hframeSymm]
        have hL1 : |z 0| + |z 1| = |x 0| + |x 1| := by
          dsimp [z]
          rw [hL1rot, hL1rot, hL1rot]
        rw [← hsym, hQ4 z hz0 hz1, hL1]
    · have hx0neg : x 0 < 0 := lt_of_not_ge hx0
      by_cases hx1 : x 1 ≤ 0
      · let z := planeRot x
        have hz0 : 0 ≤ z 0 := by dsimp [z]; simp [planeRot]; linarith
        have hz1 : z 1 ≤ 0 := by dsimp [z]; simp [planeRot]; exact le_of_lt hx0neg
        have hsym : μ.1 (A.symm z) = μ.1 (A.symm x) := by
          dsimp [z]
          exact hframeSymm x
        have hL1 : |z 0| + |z 1| = |x 0| + |x 1| := by
          dsimp [z]
          exact hL1rot x
        rw [← hsym, hQ4 z hz0 hz1, hL1]
      · have hx1pos : 0 < x 1 := lt_of_not_ge hx1
        let z := planeRot (planeRot x)
        have hz0 : 0 ≤ z 0 := by dsimp [z]; simp [planeRot]; linarith
        have hz1 : z 1 ≤ 0 := by dsimp [z]; simp [planeRot]; linarith
        have hsym : μ.1 (A.symm z) = μ.1 (A.symm x) := by
          dsimp [z]
          rw [hframeSymm, hframeSymm]
        have hL1 : |z 0| + |z 1| = |x 0| + |x 1| := by
          dsimp [z]
          rw [hL1rot, hL1rot]
        rw [← hsym, hQ4 z hz0 hz1, hL1]
  refine ⟨a, ha, ?_⟩
  intro p
  calc
    μ.1 p = μ.1 (A.symm (A p)) := by rw [A.symm_apply_apply]
    _ = a * (|(A p) 0| + |(A p) 1|) := hFormula (A p)

end AhlbergHoffman.A2.PartB.Late
