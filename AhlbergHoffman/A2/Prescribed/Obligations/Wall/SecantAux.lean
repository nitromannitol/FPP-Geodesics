/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Helpers for the secant bounds

Deterministic convexity argument behind `secant_bounds` (Part II, Section 3.2). For a norm `μ`
and a unit vector `u`, write `I = I_{u/μ(u)}` for the supporting forms `r` with `r(u) = μ(u)`.

* `secantAux_lower`: every `r ∈ I` satisfies `r v ≤ μ(A u + v) - A μ(u)` for `A > 0`;
* `secantAux_step`: a supporting form at `u + v/A` satisfies `μ(A u + v) - A μ(u) ≤ s v`;
* `secantAux_upper`: if the forms `s_A` supporting at `u + v/A` stayed at distance from `I`, a convergent
  subsequence (compactness of the supporting forms) would have its limit in `I`, a contradiction.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem secantAux_pos (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1) : 0 < μ.1 u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  exact AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0

theorem secantAux_mem_supportSet (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1)
    {s : Plane →L[ℝ] ℝ} (hs : AhlbergHoffman.Convex.IsSupporting μ.1 s) (hsu : s u = μ.1 u) :
    s ∈ supportSet μ ((μ.1 u)⁻¹ • u) := by
  have hpos := secantAux_pos μ hu
  rw [mem_supportSet]
  refine ⟨hs, ?_⟩
  rw [map_smul, smul_eq_mul, hsu, inv_mul_cancel₀ hpos.ne']

theorem secantAux_apply_eq (μ : PlaneNorm) {u : Plane} (hu : ‖u‖ = 1) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ supportSet μ ((μ.1 u)⁻¹ • u)) : r u = μ.1 u := by
  have hpos := secantAux_pos μ hu
  have h := hr.2
  rw [map_smul, smul_eq_mul] at h
  field_simp at h
  linarith

theorem secantAux_lower (μ : PlaneNorm) (u v : Plane) (hu : ‖u‖ = 1) :
    ∀ A : ℝ, 0 < A → ∀ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), r v ≤ μ.1 (A • u + v) - A * μ.1 u := by
  intro A _ r hr
  have hr' : AhlbergHoffman.Convex.IsSupporting μ.1 r := hr.1
  have hru := secantAux_apply_eq μ hu hr
  have h := AhlbergHoffman.Convex.IsSupporting.le μ.2 hr' (A • u + v)
  rw [map_add, map_smul, smul_eq_mul, hru] at h
  linarith

theorem secantAux_step (μ : PlaneNorm) (u v : Plane) {A : ℝ} (hA : 0 < A) {s : Plane →L[ℝ] ℝ}
    (hs : AhlbergHoffman.Convex.IsSupportAt μ.1 s (u + A⁻¹ • v)) :
    μ.1 (A • u + v) - A * μ.1 u ≤ s v := by
  have hx : A • (u + A⁻¹ • v) = A • u + v := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have h1 : μ.1 (A • u + v) = A * μ.1 (u + A⁻¹ • v) := by
    rw [← hx, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hA]
  have h2 : s (A • u + v) = A * s (u + A⁻¹ • v) := by
    rw [← hx, map_smul, smul_eq_mul]
  have h3 : s (A • u + v) = A * s u + s v := by
    rw [map_add, map_smul, smul_eq_mul]
  have h4 : s u ≤ μ.1 u := AhlbergHoffman.Convex.IsSupportAt.le μ.2 hs u
  have h5 : A * s u ≤ A * μ.1 u := mul_le_mul_of_nonneg_left h4 hA.le
  rw [hs.2] at h2
  linarith

theorem secantAux_ne_zero {u v : Plane} (hu : ‖u‖ = 1) {A : ℝ} (hA : ‖v‖ < A) :
    u + A⁻¹ • v ≠ 0 := by
  intro h
  have hA0 : 0 < A := lt_of_le_of_lt (norm_nonneg v) hA
  have h1 : u = -(A⁻¹ • v) := eq_neg_of_add_eq_zero_left h
  have h2 : ‖u‖ = A⁻¹ * ‖v‖ := by
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA0]
  rw [hu] at h2
  have h3 : A⁻¹ * ‖v‖ < 1 := by
    rw [inv_mul_lt_iff₀ hA0]
    linarith
  linarith

theorem secantAux_upper (μ : PlaneNorm) (u v : Plane) (hu : ‖u‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℝ, ∀ A : ℝ, 0 < A → A₀ ≤ A →
      ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), μ.1 (A • u + v) - A * μ.1 u ≤ r v + ε := by
  intro ε hε
  by_contra hcon
  have hex : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ (k : ℝ) + ‖v‖ + 1 ≤ A ∧
      ∀ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), r v + ε < μ.1 (A • u + v) - A * μ.1 u := by
    intro k
    by_contra hk
    refine hcon ⟨(k : ℝ) + ‖v‖ + 1, fun A hA0 hkA => ?_⟩
    by_contra hr
    exact hk ⟨A, hA0, hkA, fun r hr' => not_le.1 fun hh => hr ⟨r, hr', hh⟩⟩
  choose A hA0 hkA hA using hex
  have hvA : ∀ k, ‖v‖ < A k := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hkA k]
  have hsup : ∀ k, ∃ s : Plane →L[ℝ] ℝ,
      AhlbergHoffman.Convex.IsSupportAt μ.1 s (u + (A k)⁻¹ • v) := fun k =>
    AhlbergHoffman.Convex.exists_isSupportAt μ.2 (secantAux_ne_zero hu (hvA k))
  choose s hs using hsup
  have hsK : ∀ k, s k ∈ {ρ : Plane →L[ℝ] ℝ | AhlbergHoffman.Convex.IsSupporting μ.1 ρ} :=
    fun k => AhlbergHoffman.Convex.IsSupportAt.isSupporting μ.2
      (secantAux_ne_zero hu (hvA k)) (hs k)
  obtain ⟨s', hs'K, φ, hφ, hconv⟩ :=
    (AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2).tendsto_subseq hsK
  have hAφ : Tendsto (fun j => A (φ j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    have h1 : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
    have h2 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
    linarith [hkA (φ j)]
  have hxφ : Tendsto (fun j => u + (A (φ j))⁻¹ • v) atTop (𝓝 u) := by
    have h := (tendsto_const_nhds (x := u)).add
      ((tendsto_inv_atTop_zero.comp hAφ).smul_const v)
    simpa using h
  have hlim1 : Tendsto (fun j => s (φ j) (u + (A (φ j))⁻¹ • v)) atTop (𝓝 (s' u)) :=
    AhlbergHoffman.Convex.tendsto_apply_apply hconv hxφ
  have hlim2 : Tendsto (fun j => s (φ j) (u + (A (φ j))⁻¹ • v)) atTop (𝓝 (μ.1 u)) :=
    (((AhlbergHoffman.Convex.continuous_seminorm μ.1).tendsto u).comp hxφ).congr
      fun j => (hs (φ j)).2.symm
  have hs'u : s' u = μ.1 u := tendsto_nhds_unique hlim1 hlim2
  have hs'I : s' ∈ supportSet μ ((μ.1 u)⁻¹ • u) :=
    secantAux_mem_supportSet μ hu hs'K hs'u
  have hlim3 : Tendsto (fun j => s (φ j) v) atTop (𝓝 (s' v)) :=
    AhlbergHoffman.Convex.tendsto_apply_apply hconv tendsto_const_nhds
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim3).2 (s' v + ε) (by linarith)).exists
  have h1 := hA (φ j) s' hs'I
  have h2 := secantAux_step μ u v (hA0 (φ j)) (hs (φ j))
  linarith

end AhlbergHoffman.A2.Prescribed
