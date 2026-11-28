/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxStabilization

/-!
# Circular order for three proper lattice rays with finite pairwise intersections

This is the deterministic planar conclusion used for the circular order of three rays. No
shape, directional, or probabilistic hypothesis is required for the stabilization step.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem endsCCW_or_endsCCW_of_finite_intersections {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃)
    (h₁₂ : (range g₁ ∩ range g₂).Finite) (h₂₃ : (range g₂ ∩ range g₃).Finite)
    (h₁₃ : (range g₁ ∩ range g₃).Finite) :
    EndsCCW g₁ g₂ g₃ ∨ EndsCCW g₁ g₃ g₂ := by
  obtain ⟨B, hB⟩ := exists_box_bound_of_finite ((h₁₂.union h₂₃).union h₁₃)
  let N := B + (max |(g₁ 0).1| |(g₁ 0).2|).toNat +
    (max |(g₂ 0).1| |(g₂ 0).2|).toNat + (max |(g₃ 0).1| |(g₃ 0).2|).toNat + 1
  have hNpos : 0 < N := by dsimp only [N]; omega
  have hnpos : ∀ n, N ≤ n → 0 < n := fun n hn => lt_of_lt_of_le hNpos hn
  have hBN : B ≤ N := by dsimp only [N]; omega
  have hroot₁ : ∀ n, N ≤ n → max |(g₁ 0).1| |(g₁ 0).2| ≤ (n : ℤ) := by
    intro n hn
    have := Int.self_le_toNat (max |(g₁ 0).1| |(g₁ 0).2|)
    dsimp only [N] at hn
    omega
  have hroot₂ : ∀ n, N ≤ n → max |(g₂ 0).1| |(g₂ 0).2| ≤ (n : ℤ) := by
    intro n hn
    have := Int.self_le_toNat (max |(g₂ 0).1| |(g₂ 0).2|)
    dsimp only [N] at hn
    omega
  have hroot₃ : ∀ n, N ≤ n → max |(g₃ 0).1| |(g₃ 0).2| ≤ (n : ℤ) := by
    intro n hn
    have := Int.self_le_toNat (max |(g₃ 0).1| |(g₃ 0).2|)
    dsimp only [N] at hn
    omega
  have hbound₁₂ : ∀ z ∈ range g₁ ∩ range g₂, max |z.1| |z.2| < (B : ℤ) :=
    fun z hz => hB z (Or.inl (Or.inl hz))
  have hbound₂₃ : ∀ z ∈ range g₂ ∩ range g₃, max |z.1| |z.2| < (B : ℤ) :=
    fun z hz => hB z (Or.inl (Or.inr hz))
  have hbound₁₃ : ∀ z ∈ range g₁ ∩ range g₃, max |z.1| |z.2| < (B : ℤ) :=
    fun z hz => hB z (Or.inr hz)
  obtain ⟨k₁, hk₁⟩ := exists_isLastVisit_of_injective h₁.injective (hroot₁ N le_rfl)
  obtain ⟨k₂, hk₂⟩ := exists_isLastVisit_of_injective h₂.injective (hroot₂ N le_rfl)
  obtain ⟨k₃, hk₃⟩ := exists_isLastVisit_of_injective h₃.injective (hroot₃ N le_rfl)
  have hk₁₂ := disjoint_tails_of_box_containing_intersection (l := k₂) h₁ hbound₁₂ hBN hk₁
  have hk₂₃ := disjoint_tails_of_box_containing_intersection (l := k₃) h₂ hbound₂₃ hBN hk₂
  have hk₁₃ := disjoint_tails_of_box_containing_intersection (l := k₃) h₁ hbound₁₃ hBN hk₁
  have hstable : ∀ n, N ≤ n → ∃ l₁ l₂ l₃,
      IsLastVisit g₁ n l₁ ∧ IsLastVisit g₂ n l₂ ∧ IsLastVisit g₃ n l₃ ∧
      (sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃)) ↔
        sbtw (latticeAngle (g₁ l₁)) (latticeAngle (g₂ l₂)) (latticeAngle (g₃ l₃))) := by
    intro n hn
    obtain ⟨l₁, hl₁⟩ := exists_isLastVisit_of_injective h₁.injective (hroot₁ n hn)
    obtain ⟨l₂, hl₂⟩ := exists_isLastVisit_of_injective h₂.injective (hroot₂ n hn)
    obtain ⟨l₃, hl₃⟩ := exists_isLastVisit_of_injective h₃.injective (hroot₃ n hn)
    have hBn := hBN.trans hn
    refine ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃,
      lastVisit_order_stable h₁ h₂ h₃ hNpos (hnpos n hn) hk₁ hk₂ hk₃ hl₁ hl₂ hl₃ hk₁₂ hk₂₃ hk₁₃
        (disjoint_tails_of_box_containing_intersection h₁ hbound₁₂ hBn hl₁)
        (disjoint_tails_of_box_containing_intersection h₂ hbound₂₃ hBn hl₂)
        (disjoint_tails_of_box_containing_intersection h₁ hbound₁₃ hBn hl₁)⟩
  by_cases hθ : sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃))
  · left
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, horder⟩ := hstable n hn
    refine ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, ?_⟩
    exact (argCCW_iff_sbtw_latticeAngle (hl₁.ne_zero h₁.adj (hnpos n hn))
      (hl₂.ne_zero h₂.adj (hnpos n hn)) (hl₃.ne_zero h₃.adj (hnpos n hn))).mpr (horder.mp hθ)
  · right
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, horder⟩ := hstable n hn
    have hBn := hBN.trans hn
    have hl₁₂ := disjoint_tails_of_box_containing_intersection (l := l₂) h₁ hbound₁₂ hBn hl₁
    have hl₂₃ := disjoint_tails_of_box_containing_intersection (l := l₃) h₂ hbound₂₃ hBn hl₂
    have hl₁₃ := disjoint_tails_of_box_containing_intersection (l := l₃) h₁ hbound₁₃ hBn hl₁
    have hswap := (sbtw_latticeAngle_or_of_boundary (by omega : (0 : ℤ) < n)
      (boundary_iff_max_abs_eq.mpr (hl₁.max_abs_eq h₁.adj))
      (boundary_iff_max_abs_eq.mpr (hl₂.max_abs_eq h₂.adj))
      (boundary_iff_max_abs_eq.mpr (hl₃.max_abs_eq h₃.adj))
      (hl₁₂ _ _ le_rfl le_rfl) (hl₂₃ _ _ le_rfl le_rfl) (hl₁₃ _ _ le_rfl le_rfl)).resolve_left
        (fun h => hθ (horder.mpr h))
    refine ⟨l₁, l₃, l₂, hl₁, hl₃, hl₂, ?_⟩
    exact (argCCW_iff_sbtw_latticeAngle (hl₁.ne_zero h₁.adj (hnpos n hn))
      (hl₃.ne_zero h₃.adj (hnpos n hn)) (hl₂.ne_zero h₂.adj (hnpos n hn))).mpr hswap

end AhlbergHoffman.A2.PartA
