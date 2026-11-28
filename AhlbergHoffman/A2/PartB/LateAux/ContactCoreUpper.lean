/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactCore

/-!
# The upper contact from given lattice rays

The mirror of the lower contact: the ray `r` is turned into the open `A`-northwest quadrant,
and `g` is compared with the upper boundary ray `U` and the `A`-west ray `S`.
-/

@[expose] public section

open Set Filter Complex
open scoped Real

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

/-- A ray with open `A`-northwest direction lies between a ray in the closed `A`-northeast
quadrant and the `A`-west ray. -/
theorem endsCCW_northeast_northwest_west
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {U r S : ℕ → ℤ × ℤ} (hU : Planar.IsRay Planar.squareLattice U)
    (hr : Planar.IsRay Planar.squareLattice r) (hS : Planar.IsRay Planar.squareLattice S)
    (hUr : Disjoint (range U) (range r)) (hrS : Disjoint (range r) (range S))
    (hUS : (range U ∩ range S).Finite)
    (hSdir : dir S = {A.symm (EuclideanSpace.single 0 (-1))})
    {d : Plane} (hrdir : dir r = {d}) (hd0 : (A d) 0 < 0) (hd1 : 0 < (A d) 1)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) :
    EndsCCW U r S := by
  have hφ : ‖star (rotW A) * (-I)‖ = 1 := by simp [norm_rotW]
  have hz : ∀ u : Plane, (toC (A u) * star (-(-I))).re = (A u) 1 ∧
      (toC (A u) * star (-(-I))).im = -(A u) 0 := by
    intro u
    simp [toC]
  refine PartA.endsCCW_of_weakly_ordered_directions hU hr hS
    (by rw [disjoint_iff_inter_eq_empty.mp hUr]; exact finite_empty)
    (by rw [disjoint_iff_inter_eq_empty.mp hrS]; exact finite_empty) hUS hφ ?_ ?_ ?_
  · intro u hu h
    have h2 := toC_eq_of_eq_conj A hdet h
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp only [toC_re, toC_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h3 h4
    rcases hu with (hu | hu) | hu
    · have := hUd u hu; linarith [this.2]
    · rw [hrdir, mem_singleton_iff] at hu; subst hu; linarith
    · have := west_coords hSdir hu; linarith [this.1]
  · intro u hu v hv w hw
    rw [hrdir, mem_singleton_iff] at hv
    subst hv
    have hUu := hUd u hu
    have hSw := west_coords hSdir hw
    simp only [slitAngle_frame A hdet]
    obtain ⟨h1, h2⟩ := hz u
    obtain ⟨h3, h4⟩ := hz v
    obtain ⟨h5, h6⟩ := hz w
    have hSarg : (toC (A w) * star (-(-I))).arg = π / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      constructor <;> linarith [hSw.1, hSw.2]
    have hUarg : (toC (A u) * star (-(-I))).arg ≤ 0 := by
      rw [Complex.arg_of_re_nonneg (by linarith [hUu.2])]
      exact Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hUu.1])
        (norm_nonneg _))
    have hrarg : 0 ≤ (toC (A v) * star (-(-I))).arg := by
      rw [Complex.arg_nonneg_iff]; linarith
    refine ⟨hUarg.trans hrarg, ?_⟩
    rw [hSarg, Complex.arg_le_pi_div_two_iff]
    left; linarith
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir U := h1 ▸ mem_singleton u
      have hu' : u ∈ dir r := h2 ▸ mem_singleton u
      rw [hrdir, mem_singleton_iff] at hu'
      subst hu'
      linarith [(hUd u hu).1]
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir r := h1 ▸ mem_singleton u
      have hu' : u ∈ dir S := h2 ▸ mem_singleton u
      rw [hrdir, mem_singleton_iff] at hu
      subst hu
      linarith [(west_coords hSdir hu').2]
    · rintro ⟨h1, h2⟩
      have hu : u ∈ dir U := h1 ▸ mem_singleton u
      have hu' : u ∈ dir S := h2 ▸ mem_singleton u
      linarith [(west_coords hSdir hu').1, (hUd u hu).1]
