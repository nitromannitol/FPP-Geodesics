/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core

/-!
# Injectivity of the order coordinate on the upper arc: helpers (P1-23)

Frame expansion of a plane vector and the domination `ρ ≤ μ` of a supporting functional.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem frame_expand (F : R418.Frame) (x : Plane) :
    x = inner ℝ F.e₁ x • F.e₁ + inner ℝ F.e₂ x • F.e₂ := by
  have hli := F.orth.linearIndependent
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![F.e₁, F.e₂]) :=
    (hli.span_eq_top_of_card_eq_finrank' (by simp [Plane])).ge
  let b := OrthonormalBasis.mk F.orth hspan
  have := b.sum_repr' x
  simpa [Fin.sum_univ_two, b, add_comm] using this.symm

theorem le_planeNorm_of_unit (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ)
    (h : ∀ q, μ.1 q ≤ 1 → ρ q ≤ 1) (q : Plane) : ρ q ≤ μ.1 q := by
  by_cases hq : μ.1 q = 0
  · have : q = 0 := μ.2 q hq
    simp [this]
  · have hp : 0 < μ.1 q := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hq)
    have := h ((μ.1 q)⁻¹ • q)
      (by rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hp.le]; field_simp; rfl)
    rw [map_smul, smul_eq_mul] at this
    rw [inv_mul_le_iff₀ hp] at this
    simpa using this

/-- If `ρ₁ e₁ = ρ₂ e₁` and `ρ₁` has a contact direction with positive `e₂`-coordinate, then
`ρ₂ e₂ ≤ ρ₁ e₂`. -/
theorem le_of_contact (μ : PlaneNorm) (F : R418.Frame) (ρ₁ ρ₂ : Plane →L[ℝ] ℝ)
    (h2 : ∀ q, μ.1 q ≤ 1 → ρ₂ q ≤ 1) (h1 : ρ₁ F.e₁ = ρ₂ F.e₁) (d : Plane)
    (hd : μ.1 d = ρ₁ d) (hpos : 0 < inner ℝ F.e₂ d) : ρ₂ F.e₂ ≤ ρ₁ F.e₂ := by
  have hle := le_planeNorm_of_unit μ ρ₂ h2 d
  rw [hd, frame_expand F d] at hle
  simp only [map_add, map_smul, smul_eq_mul] at hle
  rw [← h1] at hle
  nlinarith

end AhlbergHoffman.Bigeo.Part1
