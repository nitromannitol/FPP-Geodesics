/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Contact arcs of a quarter-turn invariant norm

Assume that `μ` is invariant under the quarter turn `J (x₀, x₁) = (-x₁, x₀)` (the symmetry used in
the geometry lemma of `R418`; it follows from invariance under the coordinate swap and a coordinate
reflection).

* `abs_apply_rot_le`: every contact direction `u` of a supporting functional `ρ` satisfies
  `|ρ (J u)| ≤ ρ u`, that is, it lies within `π/4` of the normal of `ρ`;
* `abs_apply_rot_lt`: if moreover `μ` is differentiable off `0`, the inequality is strict;
* `exists_halfPlane_contactArc`: hence every contact arc lies in one of the four open coordinate
  half-planes.
-/

public section

open Set

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ : ℝ² →L[ℝ] ℝ}

theorem rot_eq (x : ℝ²) : rot x = !₂[-x 1, x 0] := by
  rw [eq_iff]
  simp

theorem rot_rot (x : ℝ²) : rot (rot x) = -x := by
  rw [eq_iff]
  simp

/-- Each contact direction lies within `π/4` of the normal. -/
theorem abs_apply_rot_le (hμ : ∀ x, μ x = 0 → x = 0)
    (hJ : ∀ x : ℝ², μ !₂[-x 1, x 0] = μ x) (hρ : IsSupporting μ ρ) {u : ℝ²}
    (hu : u ∈ contactArc μ ρ) : |ρ (rot u)| ≤ ρ u := by
  have hrotμ : μ (rot u) = μ u := by rw [rot_eq, hJ]
  rw [abs_le]
  constructor
  · have := hρ.le hμ (-rot u)
    rw [map_neg, map_neg_eq_map, hrotμ, hu.2] at this
    linarith
  · have := hρ.le hμ (rot u)
    rwa [hrotμ, hu.2] at this

/-- If `μ` is differentiable off `0`, each contact direction lies strictly within `π/4` of the
normal. -/
theorem abs_apply_rot_lt (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (hJ : ∀ x : ℝ², μ !₂[-x 1, x 0] = μ x)
    (hρ : IsSupporting μ ρ) {u : ℝ²} (hu : u ∈ contactArc μ ρ) : |ρ (rot u)| < ρ u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [contactArc] at hu
  have hdu := hd u hu0
  have hρeq := (isSupportAt_of_mem_contactArc hρ hu).eq_fderiv hμ hdu
  have hrotμ : ∀ x, μ (rot x) = μ x := fun x ↦ by rw [rot_eq, hJ]
  have key : ∀ T : ℝ² →L[ℝ] ℝ², (∀ x, μ (T x) = μ x) → (∀ x, T (T x) = -x) →
      ρ (T u) ≠ ρ u := by
    intro T hT hTT heq
    have hσ : IsSupportAt μ (ρ.comp T) u := by
      rw [isSupportAt_iff hμ]
      refine ⟨fun q ↦ ?_, ?_⟩
      · rw [ContinuousLinearMap.comp_apply, ← hT q]
        exact hρ.le hμ (T q)
      · rw [ContinuousLinearMap.comp_apply, heq, hu.2]
    have hcomp : ρ.comp T = ρ := (hσ.eq_fderiv hμ hdu).trans hρeq.symm
    apply hρ.ne_zero
    ext q
    have h2 := congrArg (fun f : ℝ² →L[ℝ] ℝ ↦ f (T q)) hcomp
    have h3 := congrArg (fun f : ℝ² →L[ℝ] ℝ ↦ f q) hcomp
    simp only [ContinuousLinearMap.comp_apply] at h2 h3
    rw [hTT, map_neg] at h2
    rw [zero_apply]
    linarith
  have hle := abs_apply_rot_le hμ hJ hρ hu
  rw [abs_le] at hle
  rw [abs_lt]
  constructor
  · refine lt_of_le_of_ne hle.1 fun h ↦ ?_
    refine key (-rot) (fun x ↦ ?_) (fun x ↦ ?_) ?_
    · rw [neg_apply, map_neg_eq_map, hrotμ]
    · rw [neg_apply, neg_apply, map_neg, rot_rot,
        neg_neg]
    · rw [neg_apply, map_neg]
      linarith
  · exact lt_of_le_of_ne hle.2 (key rot hrotμ rot_rot)

theorem pos_of_abs_lt {a0 a1 u0 u1 : ℝ} (h : |a1 * u0 - a0 * u1| < a0 * u0 + a1 * u1)
    (ha : |a1| ≤ a0) : 0 < u0 := by
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at ha
  by_contra hu0
  push Not at hu0
  rcases le_total u1 0 with hu1 | hu1
  · have p1 : (a0 - a1) * u0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu0
    have p2 : (a0 + a1) * u1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu1
    nlinarith
  · have p1 : (a0 + a1) * u0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu0
    have p2 : 0 ≤ (a0 - a1) * u1 := mul_nonneg (by linarith) hu1
    nlinarith

theorem pos_of_abs_lt' {a0 a1 u0 u1 P Q : ℝ} (hQ : a1 * u0 - a0 * u1 = Q)
    (hP : a0 * u0 + a1 * u1 = P) (h : |Q| < P) (ha : |a1| ≤ a0) : 0 < u0 :=
  pos_of_abs_lt (by rwa [hQ, hP]) ha

/-- **Contact arcs lie in coordinate half-planes.** If `μ` is invariant under the quarter turn and
differentiable off `0`, the contact arc of every supporting functional lies in one of the four
open coordinate half-planes `{s * u i > 0}`. -/
theorem exists_halfPlane_contactArc (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (hJ : ∀ x : ℝ², μ !₂[-x 1, x 0] = μ x)
    (hρ : IsSupporting μ ρ) :
    ∃ (i : Fin 2) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ u ∈ contactArc μ ρ, 0 < s * u i := by
  set a0 := ρ e0
  set a1 := ρ e1
  have hρu : ∀ u : ℝ², ρ u = a0 * u 0 + a1 * u 1 := fun u ↦ by
    conv_lhs => rw [decomp u]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hρrot : ∀ u : ℝ², ρ (rot u) = a1 * u 0 - a0 * u 1 := fun u ↦ by
    rw [hρu, rot_apply_zero, rot_apply_one]
    ring
  have key : ∀ u ∈ contactArc μ ρ, |a1 * u 0 - a0 * u 1| < a0 * u 0 + a1 * u 1 :=
    fun u hu ↦ by
      have := abs_apply_rot_lt hμ hd hJ hρ hu
      rwa [hρrot, hρu] at this
  rcases le_total |a1| |a0| with h | h
  · rcases le_total 0 a0 with ha0 | ha0
    · refine ⟨0, 1, Or.inl rfl, fun u hu ↦ ?_⟩
      rw [one_mul]
      exact pos_of_abs_lt (key u hu) (by rwa [abs_of_nonneg ha0] at h)
    · refine ⟨0, -1, Or.inr rfl, fun u hu ↦ ?_⟩
      have := pos_of_abs_lt' (a0 := -a0) (a1 := -a1) (u0 := -u 0) (u1 := -u 1)
        (by ring) (by ring) (key u hu) (by rw [abs_neg]; rwa [abs_of_nonpos ha0] at h)
      linarith
  · rcases le_total 0 a1 with ha1 | ha1
    · refine ⟨1, 1, Or.inl rfl, fun u hu ↦ ?_⟩
      rw [one_mul]
      exact pos_of_abs_lt' (a0 := a1) (a1 := -a0) (u0 := u 1) (u1 := -u 0)
        (by ring) (by ring) (key u hu) (by rw [abs_neg]; rwa [abs_of_nonneg ha1] at h)
    · refine ⟨1, -1, Or.inr rfl, fun u hu ↦ ?_⟩
      have := pos_of_abs_lt' (a0 := -a1) (a1 := a0) (u0 := -u 1) (u1 := u 0)
        (by ring) (by ring) (key u hu) (by rwa [abs_of_nonpos ha1] at h)
      linarith

end AhlbergHoffman.Convex
