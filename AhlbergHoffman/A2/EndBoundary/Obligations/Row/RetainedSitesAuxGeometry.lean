/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.CoalescingArms
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RetainedSitesAux

/-!
# Deterministic part of the last occupied site of a direction

On one metric configuration, the occupied row sites of one direction `v` not parallel to the row vector
`τ` form a set bounded above (Part IV, Section 6): the forward arms of these sites fall into at most two
coalescence classes, likewise the backward arms (from the absence of three ends in one group), so an
unbounded set has infinitely many sites whose selected lines have coalescing forward and backward arms,
hence one common range, and one arm of this line then has `τ`-direction as an accumulation direction.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Multiples of a lattice vector. -/
theorem retainedSites_toPlane_zsmul (j : ℤ) (τ : ℤ × ℤ) : toPlane (j • τ) = (j : ℝ) • toPlane τ := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The direction of a positive multiple of a lattice vector. -/
theorem retainedSites_unitDir_zsmul {j : ℤ} (hj : 0 < j) (τ : ℤ × ℤ) : unitDir (j • τ) = unitDir τ := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  unfold unitDir
  rw [retainedSites_toPlane_zsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hj', smul_smul]
  by_cases h0 : ‖toPlane τ‖ = 0
  · rw [norm_eq_zero.1 h0]
    simp
  · congr 1
    field_simp

/-- The direction of a nonzero lattice vector is a unit vector. -/
theorem retainedSites_norm_unitDir {τ : ℤ × ℤ} (hτ : toPlane τ ≠ 0) : ‖unitDir τ‖ = 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hτ)]

/-- A set of integers unbounded above, all of whose multiples of a nonzero lattice vector lie in the range of an
injective path, forces the direction of the lattice vector to recur along one of the two arms of the path. -/
theorem retainedSites_recur_of_range (Q₀ : ℤ → ℤ × ℤ) (τ : ℤ × ℤ) (hτ : toPlane τ ≠ 0) (S : Set ℤ)
    (hS : ∀ N : ℤ, ∃ j ∈ S, N < j) (hrange : ∀ j ∈ S, j • τ ∈ Set.range Q₀) :
    (∃ᶠ k : ℕ in atTop, unitDir (Q₀ (k : ℤ)) = unitDir τ) ∨
      (∃ᶠ k : ℕ in atTop, unitDir (Q₀ (-(k : ℤ))) = unitDir τ) := by
  by_contra hcon
  rw [not_or, Filter.not_frequently, Filter.not_frequently] at hcon
  obtain ⟨hf, hb⟩ := hcon
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hf
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hb
  have hinj : Function.Injective fun j : ℤ => j • τ := by
    intro j j' hjj'
    have h := congrArg toPlane hjj'
    simp only [retainedSites_toPlane_zsmul] at h
    exact_mod_cast smul_left_injective ℝ hτ h
  have hfin : {j : ℤ | j ∈ S ∧ 0 < j}.Finite := by
    refine Set.Finite.subset (((Set.finite_Icc (-((K₁ + K₂ : ℕ) : ℤ)) ((K₁ + K₂ : ℕ) : ℤ)).image Q₀).preimage
      (hinj.injOn)) ?_
    rintro j ⟨hjS, hj0⟩
    obtain ⟨m, hm⟩ := hrange j hjS
    have hu : unitDir (Q₀ m) = unitDir τ := by
      rw [hm]
      exact retainedSites_unitDir_zsmul hj0 τ
    refine ⟨m, ?_, hm⟩
    by_contra hmem
    rw [Set.mem_Icc, not_and_or] at hmem
    rcases le_or_gt 0 m with hm0 | hm0
    · have hge : K₁ + K₂ ≤ m.toNat := by omega
      have h := hK₁ m.toNat (by omega)
      apply h
      have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
      rw [this]
      exact hu
    · have hge : K₁ + K₂ ≤ (-m).toNat := by omega
      have h := hK₂ (-m).toNat (by omega)
      apply h
      have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      rw [this, neg_neg]
      exact hu
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨j, hjS, hjN⟩ := hS (max N 0)
  have := hN ⟨hjS, lt_of_le_of_lt (le_max_right N 0) hjN⟩
  have := lt_of_le_of_lt (le_max_left N 0) hjN
  omega

/-- A linear form with singleton contact arc `{u}` is a supporting form at `u / μ(u)`. -/
theorem retainedSites_mem_supportSet (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (u : Plane)
    (h : contactArc μ r = {u}) : r ∈ supportSet μ ((μ.1 u)⁻¹ • u) := by
  have hu : u ∈ contactArc μ r := by rw [h]; rfl
  have hu1 : ‖u‖ = 1 := hu.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have hμu : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0
  have hrp : r ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul, smul_eq_mul, ← hu.2, inv_mul_cancel₀ hμu.ne']
  refine ⟨⟨(μ.1 u)⁻¹ • u, ?_, hrp, fun q hq => (retainedSites_le_of_contactArc_singleton μ r u h q).trans hq⟩,
    hrp⟩
  rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg _ _)]
  exact inv_mul_cancel₀ hμu.ne'

end AhlbergHoffman.A2.EndBoundary
