/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Countably many flat pieces

For a norm `μ` on the plane, only countably many supporting functionals have a contact arc with
more than one point. If `u ≠ v` lie in the contact arc of `ρ`, then `μ = ρ` on the open cone
spanned by `u` and `v`; a point of a countable dense set in that cone determines `ρ`, because two
linear functionals agreeing on a nonempty open set are equal. No smoothness or symmetry of `μ` is
needed.
-/

public section

open Set Metric

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ σ : ℝ² →L[ℝ] ℝ}

/-- The determinant `x₀ y₁ - x₁ y₀`. -/
noncomputable def det (x y : ℝ²) : ℝ := x 0 * y 1 - x 1 * y 0

theorem continuous_det_right (x : ℝ²) : Continuous fun y : ℝ² ↦ det x y := by
  unfold det
  fun_prop

theorem continuous_det_left (y : ℝ²) : Continuous fun x : ℝ² ↦ det x y := by
  unfold det
  fun_prop

/-- Two linear functionals agreeing on a neighbourhood of a point are equal. -/
theorem eq_of_eqOn_open {U : Set ℝ²} (hU : IsOpen U) {d : ℝ²} (hd : d ∈ U)
    (h : ∀ y ∈ U, ρ y = σ y) : ρ = σ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU d hd
  have key : ∀ v : ℝ², ‖v‖ = 1 → ρ v = σ v := by
    intro v hv
    have hmem : d + (ε / 2) • v ∈ U := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    have h1 := h _ hmem
    rw [map_add, map_add, map_smul, map_smul, h d hd, smul_eq_mul, smul_eq_mul] at h1
    have hε2 : ε / 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hε2 (by linarith)
  ext q
  conv_lhs => rw [decomp q]
  conv_rhs => rw [decomp q]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, key e0 (by simp),
    key e1 (by simp)]

/-- Two points of a contact arc are linearly independent unless they are equal. -/
theorem det_ne_zero_of_mem_contactArc (hμ : ∀ x, μ x = 0 → x = 0) {u v : ℝ²}
    (hu : u ∈ contactArc μ ρ) (hv : v ∈ contactArc μ ρ) (huv : u ≠ v) : det u v ≠ 0 := by
  intro hδ
  have hu1 := norm_sq_eq u
  have hv1 := norm_sq_eq v
  rw [hu.1] at hu1
  rw [hv.1] at hv1
  unfold det at hδ
  have hc : (u 0 * v 0 + u 1 * v 1) ^ 2 = 1 := by nlinarith
  have hc' : (u 0 * v 0 + u 1 * v 1 - 1) * (u 0 * v 0 + u 1 * v 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hc' with h | h
  · apply huv
    have hs : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by nlinarith
    rw [eq_iff]
    constructor <;> nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  · have hs : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by nlinarith
    have hvu : v = -u := by
      rw [eq_iff]
      simp only [PiLp.neg_apply]
      constructor <;> nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
    have h1 := hu.2
    have h2 := hv.2
    rw [hvu, map_neg_eq_map, map_neg, h1] at h2
    have hμu : μ u = 0 := by linarith
    have hn := hu.1
    rw [hμ u hμu, norm_zero] at hn
    exact zero_ne_one hn

/-- A nontrivial contact arc gives an open set on which `μ = ρ`. -/
theorem exists_isOpen_eq_of_nontrivial (hμ : ∀ x, μ x = 0 → x = 0) (hρ : IsSupporting μ ρ)
    (hnt : (contactArc μ ρ).Nontrivial) :
    ∃ U : Set ℝ², IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, μ y = ρ y := by
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hδ := det_ne_zero_of_mem_contactArc hμ hu hv huv
  set δ := det u v with hδdef
  refine ⟨{y | 0 < δ * det u y ∧ 0 < δ * det y v}, ?_, ⟨u + v, ?_⟩, ?_⟩
  · exact (isOpen_lt continuous_const (continuous_const.mul (continuous_det_right u))).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_det_left v)))
  · have h1 : det u (u + v) = δ := by
      simp only [hδdef, det, PiLp.add_apply]
      ring
    have h2 : det (u + v) v = δ := by
      simp only [hδdef, det, PiLp.add_apply]
      ring
    show 0 < δ * det u (u + v) ∧ 0 < δ * det (u + v) v
    rw [h1, h2]
    exact ⟨mul_self_pos.2 hδ, mul_self_pos.2 hδ⟩
  · rintro y ⟨hy1, hy2⟩
    have hδδ : 0 < δ * δ := mul_self_pos.2 hδ
    have hα : 0 < det y v / δ := by
      have : det y v / δ = (δ * det y v) / (δ * δ) := by field_simp
      rw [this]
      exact div_pos hy2 hδδ
    have hβ : 0 < det u y / δ := by
      have : det u y / δ = (δ * det u y) / (δ * δ) := by field_simp
      rw [this]
      exact div_pos hy1 hδδ
    have hy : y = (det y v / δ) • u + (det u y / δ) • v := by
      rw [eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hδdef, det] at hδ ⊢
      constructor <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ] <;> ring
    refine le_antisymm ?_ (hρ.le hμ y)
    calc μ y = μ ((det y v / δ) • u + (det u y / δ) • v) := by rw [← hy]
      _ ≤ μ ((det y v / δ) • u) + μ ((det u y / δ) • v) := map_add_le_add _ _ _
      _ = det y v / δ * μ u + det u y / δ * μ v := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hα.le,
            Real.norm_of_nonneg hβ.le]
      _ = det y v / δ * ρ u + det u y / δ * ρ v := by rw [hu.2, hv.2]
      _ = ρ y := by
          conv_rhs => rw [hy]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Countably many flat pieces.** Only countably many supporting functionals have a contact arc
with more than one point. -/
theorem countable_setOf_nontrivial_contactArc (hμ : ∀ x, μ x = 0 → x = 0) :
    {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ ∧ (contactArc μ ρ).Nontrivial}.Countable := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ²
  have hex : ∀ ρ ∈ {ρ : ℝ² →L[ℝ] ℝ | IsSupporting μ ρ ∧ (contactArc μ ρ).Nontrivial},
      ∃ d, d ∈ D ∧ ∃ U : Set ℝ², IsOpen U ∧ d ∈ U ∧ ∀ y ∈ U, μ y = ρ y := by
    rintro ρ ⟨hρ, hnt⟩
    obtain ⟨U, hU, hUne, hUeq⟩ := exists_isOpen_eq_of_nontrivial hμ hρ hnt
    obtain ⟨d, hdD, hdU⟩ := hDd.exists_mem_open hU hUne
    exact ⟨d, hdD, U, hU, hdU, hUeq⟩
  choose! f hfD hfU using hex
  refine MapsTo.countable_of_injOn (f := f) (fun ρ hρ ↦ hfD ρ hρ) ?_ hDc
  intro ρ hρ σ hσ hfeq
  obtain ⟨U, hU, hdU, hUeq⟩ := hfU ρ hρ
  obtain ⟨V, hV, hdV, hVeq⟩ := hfU σ hσ
  rw [hfeq] at hdU
  exact eq_of_eqOn_open (hU.inter hV) ⟨hdU, hdV⟩ fun y hy ↦
    (hUeq y hy.1).symm.trans (hVeq y hy.2)

end AhlbergHoffman.Convex
