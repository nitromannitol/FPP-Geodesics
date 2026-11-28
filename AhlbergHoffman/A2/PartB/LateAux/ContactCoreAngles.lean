/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Separation
public import AhlbergHoffman.A2.PartB.LateAux.West.Sector

/-!
# End orders of lattice rays from `A`-frame direction data

Two applications of the weakly ordered direction criterion: a ray with an open
`A`-southwest direction lies between the `A`-west ray and a ray with directions in the closed
`A`-southeast quadrant, and the `A`-west ray follows a pair of rays with directions in the
closed southeast and northeast quadrants.
-/

@[expose] public section

open Set Filter Complex
open scoped Real

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem norm_rotW (A : Plane ≃ₗᵢ[ℝ] Plane) : ‖rotW A‖ = 1 := by
  have h := norm_toC (A (EuclideanSpace.single 0 1))
  rw [A.norm_map] at h
  simpa [rotW] using h

theorem slitAngle_frame (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    (φ' : ℂ) (u : Plane) :
    PartA.slitAngle (star (rotW A) * φ') u = (toC (A u) * star (-φ')).arg := by
  unfold PartA.slitAngle
  rw [toC_rot A hdet]
  show (toC u * star (-(star (rotW A) * φ'))).arg = _
  congr 1
  simp only [star_neg, star_mul', star_star]
  ring

theorem toC_eq_of_eq_conj (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {φ' : ℂ} {u : Plane} (h : PartA.planeToComplex u = star (rotW A) * φ') :
    toC (A u) = φ' := by
  rw [toC_rot A hdet]
  have h' : toC u = star (rotW A) * φ' := h
  rw [h', ← mul_assoc]
  have : rotW A * star (rotW A) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', norm_rotW]
    simp
  rw [this, one_mul]

theorem toC_re (x : Plane) : (toC x).re = x 0 := rfl

theorem toC_im (x : Plane) : (toC x).im = x 1 := rfl

theorem west_coords {A : Plane ≃ₗᵢ[ℝ] Plane} {S : ℕ → ℤ × ℤ}
    (hS : dir S = {A.symm (EuclideanSpace.single 0 (-1))}) {u : Plane} (hu : u ∈ dir S) :
    (A u) 0 = -1 ∧ (A u) 1 = 0 := by
  rw [hS, mem_singleton_iff] at hu
  subst hu
  simp

theorem norm_coords (A : Plane ≃ₗᵢ[ℝ] Plane) {u : Plane} (hu : ‖u‖ = 1) :
    ((A u) 0) ^ 2 + ((A u) 1) ^ 2 = 1 := by
  have h := congrArg (fun t => t ^ 2) (A.norm_map u)
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hu, one_pow] at h
  simpa using h

/-- A ray with open `A`-southwest direction lies between the `A`-west ray and a ray with
directions in the closed `A`-southeast quadrant. -/
theorem endsCCW_west_southwest_southeast
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {S r L : ℕ → ℤ × ℤ} (hS : Planar.IsRay Planar.squareLattice S)
    (hr : Planar.IsRay Planar.squareLattice r) (hL : Planar.IsRay Planar.squareLattice L)
    (hSr : Disjoint (range S) (range r)) (hrL : Disjoint (range r) (range L))
    (hSL : (range S ∩ range L).Finite)
    (hSdir : dir S = {A.symm (EuclideanSpace.single 0 (-1))})
    {d : Plane} (hrdir : dir r = {d}) (hd0 : (A d) 0 < 0) (hd1 : (A d) 1 < 0)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) :
    EndsCCW S r L := by
  have hφ : ‖star (rotW A) * I‖ = 1 := by simp [norm_rotW]
  have hz : ∀ u : Plane, (toC (A u) * star (-I)).re = -(A u) 1 ∧
      (toC (A u) * star (-I)).im = (A u) 0 := by
    intro u
    simp [toC]
  refine PartA.endsCCW_of_weakly_ordered_directions hS hr hL
    (by rw [disjoint_iff_inter_eq_empty.mp hSr]; exact finite_empty)
    (by rw [disjoint_iff_inter_eq_empty.mp hrL]; exact finite_empty) hSL hφ ?_ ?_ ?_
  · intro u hu
    have hu' : PartA.planeToComplex u = star (rotW A) * I → False := by
      intro h
      have h2 := toC_eq_of_eq_conj A hdet h
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp only [toC_re, toC_im, Complex.I_re, Complex.I_im] at h3 h4
      rcases hu with (hu | hu) | hu
      · have := west_coords hSdir hu; linarith [this.1]
      · rw [hrdir, mem_singleton_iff] at hu; subst hu; linarith
      · have := hLd u hu; linarith [this.2]
    exact hu'
  · intro u hu v hv w hw
    rw [hrdir, mem_singleton_iff] at hv
    subst hv
    have hSu := west_coords hSdir hu
    have hLw := hLd w hw
    simp only [slitAngle_frame A hdet]
    obtain ⟨h1, h2⟩ := hz u
    obtain ⟨h3, h4⟩ := hz v
    obtain ⟨h5, h6⟩ := hz w
    have hSarg : (toC (A u) * star (-I)).arg = -(π / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      constructor <;> linarith [hSu.1, hSu.2]
    refine ⟨?_, ?_⟩
    · rw [hSarg, neg_pi_div_two_le_arg_iff]
      left; linarith
    · have hneg : (toC (A v) * star (-I)).arg < 0 := by
        rw [Complex.arg_neg_iff]; linarith
      have hnn : 0 ≤ (toC (A w) * star (-I)).arg := by
        rw [Complex.arg_nonneg_iff]; linarith [hLw.1]
      linarith
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir S := h1 ▸ mem_singleton u
      have hu' : u ∈ dir r := h2 ▸ mem_singleton u
      rw [hrdir, mem_singleton_iff] at hu'
      subst hu'
      linarith [(west_coords hSdir hu).2]
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir r := h1 ▸ mem_singleton u
      have hu' : u ∈ dir L := h2 ▸ mem_singleton u
      rw [hrdir, mem_singleton_iff] at hu
      subst hu
      linarith [(hLd u hu').1]
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir S := h1 ▸ mem_singleton u
      have hu' : u ∈ dir L := h2 ▸ mem_singleton u
      linarith [(west_coords hSdir hu).1, (hLd u hu').1]

/-- The `A`-northwest unit complex number. -/
noncomputable def nwDir : ℂ := ⟨-(√2 / 2), √2 / 2⟩

theorem norm_nwDir : ‖nwDir‖ = 1 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : ‖nwDir‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [nwDir]
    linear_combination (1 / 2) * h2
  have h0 := norm_nonneg nwDir
  exact (pow_eq_one_iff_of_nonneg h0 two_ne_zero).mp h

/-- The `A`-west ray follows a ray in the closed `A`-southeast quadrant and a ray in the
closed `A`-northeast quadrant, when their direction sets are not a common singleton. -/
theorem endsCCW_southeast_northeast_west
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {S L U : ℕ → ℤ × ℤ} (hS : Planar.IsRay Planar.squareLattice S)
    (hL : Planar.IsRay Planar.squareLattice L) (hU : Planar.IsRay Planar.squareLattice U)
    (hSL : (range S ∩ range L).Finite) (hLU : (range L ∩ range U).Finite)
    (hSU : (range S ∩ range U).Finite)
    (hSdir : dir S = {A.symm (EuclideanSpace.single 0 (-1))})
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L) :
    EndsCCW L U S := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 0 < √2 / 2 := by positivity
  have hφ : ‖star (rotW A) * nwDir‖ = 1 := by simp [norm_rotW, norm_nwDir]
  have hz : ∀ u : Plane, (toC (A u) * star (-nwDir)).re = (√2 / 2) * ((A u) 0 - (A u) 1) ∧
      (toC (A u) * star (-nwDir)).im = (√2 / 2) * ((A u) 0 + (A u) 1) := by
    intro u
    simp [toC, nwDir]
    constructor <;> ring
  have hznorm : ∀ u : Plane, ‖u‖ = 1 → ‖toC (A u) * star (-nwDir)‖ = 1 := by
    intro u hu
    rw [norm_mul, norm_star, norm_neg, norm_nwDir, norm_toC, A.norm_map, hu, mul_one]
  refine (PartA.endsCCW_of_weakly_ordered_directions hS hL hU hSL hLU hSU hφ ?_ ?_ ?_).rotate
  · intro u hu h
    have h2' := toC_eq_of_eq_conj A hdet h
    have h3 := congrArg Complex.re h2'
    have h4 := congrArg Complex.im h2'
    simp only [toC_re, toC_im, nwDir] at h3 h4
    rcases hu with (hu | hu) | hu
    · have := west_coords hSdir hu; linarith [this.1, this.2]
    · have := hLd u hu; linarith [this.1]
    · have := hUd u hu; linarith [this.1]
  · intro u hu v hv w hw
    have hSu := west_coords hSdir hu
    have hLv := hLd v hv
    have hUw := hUd w hw
    simp only [slitAngle_frame A hdet]
    obtain ⟨h1, h2⟩ := hz u
    obtain ⟨h3, h4⟩ := hz v
    obtain ⟨h5, h6⟩ := hz w
    have hvn : ‖v‖ = 1 := hv.1
    have hwn : ‖w‖ = 1 := hw.1
    have hre_v : 0 ≤ (toC (A v) * star (-nwDir)).re := by
      rw [h3]; exact mul_nonneg hc.le (by linarith only [hLv.1, hLv.2])
    have hSL : (toC (A u) * star (-nwDir)).arg ≤ (toC (A v) * star (-nwDir)).arg := by
      have h7 : ¬ (-(π / 2) ≤ (toC (A u) * star (-nwDir)).arg) := by
        rw [neg_pi_div_two_le_arg_iff]
        push Not
        constructor
        · rw [h1, hSu.1, hSu.2]; linarith only [hc]
        · rw [h2, hSu.1, hSu.2]; linarith only [hc]
      have h8 : -(π / 2) ≤ (toC (A v) * star (-nwDir)).arg := by
        rw [neg_pi_div_two_le_arg_iff]
        left; exact hre_v
      exact (not_le.mp h7).le.trans h8
    refine ⟨hSL, ?_⟩
    by_cases hre : 0 ≤ (toC (A w) * star (-nwDir)).re
    · rw [Complex.arg_of_re_nonneg hre_v, Complex.arg_of_re_nonneg hre,
        hznorm v hvn, hznorm w hwn, div_one, div_one, h4, h6]
      apply Real.arcsin_le_arcsin
      have n1 := norm_coords A hvn
      have n2 := norm_coords A hwn
      have hv1 : (A v) 0 + (A v) 1 ≤ 1 := by
        by_contra h
        push Not at h
        linarith only [n1, hLv.2, sq_nonneg ((A v) 1), mul_nonneg hLv.1 (neg_nonneg.mpr hLv.2),
          mul_nonneg hLv.1 (sub_nonneg.mpr h.le), h]
      have hw1 : 1 ≤ (A w) 0 + (A w) 1 := by
        by_contra h
        push Not at h
        linarith only [n2, mul_nonneg hUw.1 (sub_nonneg.mpr h.le),
          mul_nonneg hUw.2 (sub_nonneg.mpr h.le), mul_nonneg hUw.1 hUw.2, h]
      exact mul_le_mul_of_nonneg_left (hv1.trans hw1) hc.le
    · push Not at hre
      have h9 : ¬ (toC (A w) * star (-nwDir)).arg ≤ π / 2 := by
        rw [Complex.arg_le_pi_div_two_iff]
        push Not
        have him : 0 ≤ (A w) 0 + (A w) 1 := by linarith only [hUw.1, hUw.2]
        exact ⟨hre, by rw [h6]; exact mul_nonneg hc.le him⟩
      have h10 : (toC (A v) * star (-nwDir)).arg ≤ π / 2 := by
        rw [Complex.arg_le_pi_div_two_iff]
        left; exact hre_v
      exact h10.trans (not_le.mp h9).le
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir S := h1 ▸ mem_singleton u
      have hu' : u ∈ dir L := h2 ▸ mem_singleton u
      linarith [(west_coords hSdir hu).1, (hLd u hu').1]
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir L := h1 ▸ mem_singleton u
      have hu' : u ∈ dir U := h2 ▸ mem_singleton u
      rw [hrot] at hu'
      obtain ⟨x, hx, hxu⟩ := hu'
      rw [h1, mem_singleton_iff] at hx
      subst hx
      have e0 := congrArg (fun p : Plane => p 0) hxu
      have e1 := congrArg (fun p : Plane => p 1) hxu
      simp [planeRot] at e0 e1
      have hn : ‖x‖ = 1 := hu.1
      have hn2 := norm_coords (LinearIsometryEquiv.refl ℝ Plane) hn
      simp at hn2
      have hx0 : x 0 = 0 := by linarith only [e0, e1]
      have hx1 : x 1 = 0 := by linarith only [e0, e1]
      rw [hx0, hx1] at hn2
      norm_num at hn2
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir S := h1 ▸ mem_singleton u
      have hu' : u ∈ dir U := h2 ▸ mem_singleton u
      linarith [(west_coords hSdir hu).1, (hUd u hu').1]

end AhlbergHoffman.A2.PartB.Late
