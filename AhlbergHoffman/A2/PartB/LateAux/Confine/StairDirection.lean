/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.Staircase

/-! # A lattice staircase direction inside the open west quadrant of any frame -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set

theorem frame_apply_toPlane (A : Plane ≃ₗᵢ[ℝ] Plane) (d : ℤ × ℤ) (i : Fin 2) :
    (A (toPlane d)) i = (d.1 : ℝ) * (A (toPlane (1, 0))) i + (d.2 : ℝ) * (A (toPlane (0, 1))) i := by
  have h : toPlane d = (d.1 : ℝ) • toPlane (1, 0) + (d.2 : ℝ) • toPlane (0, 1) := by
    ext j
    fin_cases j <;> simp [toPlane]
  rw [h, map_add, map_smul, map_smul]
  simp

private theorem frame_columns (A : Plane ≃ₗᵢ[ℝ] Plane) :
    (A (toPlane (1, 0))) 0 ^ 2 + (A (toPlane (1, 0))) 1 ^ 2 = 1 ∧
    (A (toPlane (0, 1))) 0 ^ 2 + (A (toPlane (0, 1))) 1 ^ 2 = 1 ∧
    (A (toPlane (1, 0))) 0 * (A (toPlane (0, 1))) 0 +
      (A (toPlane (1, 0))) 1 * (A (toPlane (0, 1))) 1 = 0 := by
  have n1 : ‖A (toPlane (1, 0))‖ = 1 := by
    rw [A.norm_map]; exact norm_toPlane_of_unitStep (Or.inl rfl)
  have n2 : ‖A (toPlane (0, 1))‖ = 1 := by
    rw [A.norm_map]; exact norm_toPlane_of_unitStep (Or.inr (Or.inr (Or.inl rfl)))
  have i12 : inner ℝ (A (toPlane (1, 0))) (A (toPlane (0, 1))) = 0 := by
    rw [A.inner_map_map]
    simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · have := n1
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    simpa [sq_abs] using this
  · have := n2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    simpa [sq_abs] using this
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at i12
    linarith

private theorem west_of_lt {x y : ℝ} (h : |y| < |x|) {t : ℝ} (ht : t * x = -|x|) :
    (t + t) * x + |(t + t) * y| < 0 := by
  have : |t| = 1 := by
    by_contra hne
    have h1 : |t| * |x| = |x| := by rw [← abs_mul, ht, abs_neg, abs_abs]
    have hx : 0 < |x| := lt_of_le_of_lt (abs_nonneg y) h
    exact hne (by nlinarith)
  rw [show (t + t) * x = 2 * (t * x) by ring, ht, abs_mul, show t + t = 2 * t by ring,
    abs_mul, this]
  norm_num
  linarith [abs_nonneg y]

private theorem diag_cancel {a0 a1 b0 b1 σ τ : ℝ} (c1 : a0 ^ 2 + a1 ^ 2 = 1)
    (c3 : a0 * b0 + a1 * b1 = 0) (hb0sq : b0 ^ 2 = a1 ^ 2) (hb1sq : b1 ^ 2 = a0 ^ 2)
    (h : |a1| = |a0|) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hσx : σ * a0 = -|a0|) (hτx : τ * b0 = -|b0|) :
    σ * a0 + τ * b0 + |σ * a1 + τ * b1| < 0 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have ha : a1 ^ 2 = a0 ^ 2 := by rw [← sq_abs a1, ← sq_abs a0, h]
  have e3 : |b0| = |a0| := by
    have : b0 ^ 2 = a0 ^ 2 := by rw [hb0sq, ha]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 this
  have e4 : a0 ^ 2 = 1 / 2 := by linarith
  have hsq : (σ * a1 + τ * b1) ^ 2 = a1 ^ 2 + b1 ^ 2 - 2 * (σ * a0) * (τ * b0) := by
    linear_combination a1 ^ 2 * hσ2 + b1 ^ 2 * hτ2 + 2 * σ * τ * c3
  have hz : (σ * a1 + τ * b1) ^ 2 = 0 := by
    rw [hsq, hσx, hτx, e3, ha, hb1sq]
    have : |a0| * |a0| = a0 ^ 2 := by rw [sq]; exact abs_mul_abs_self a0
    nlinarith
  have h0 : σ * a1 + τ * b1 = 0 := by simpa using hz
  rw [h0, abs_zero, hσx, hτx, e3]
  have : 0 < |a0| := by
    apply abs_pos.2
    intro h00
    rw [h00] at e4
    norm_num at e4
  linarith

/-- Some sum of two compatible unit steps points into the open west quadrant of the frame. -/
theorem exists_stair_direction (A : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ s₀ s₁ : ℤ × ℤ, IsUnitStep s₀ ∧ IsUnitStep s₁ ∧ 0 ≤ s₀.1 * s₁.1 + s₀.2 * s₁.2 ∧
      (A (toPlane s₀ + toPlane s₁)) 0 + |(A (toPlane s₀ + toPlane s₁)) 1| < 0 := by
  obtain ⟨c1, c2, c3⟩ := frame_columns A
  set a0 := (A (toPlane (1, 0))) 0 with ha0
  set a1 := (A (toPlane (1, 0))) 1 with ha1
  set b0 := (A (toPlane (0, 1))) 0 with hb0
  set b1 := (A (toPlane (0, 1))) 1 with hb1
  have hb0sq : b0 ^ 2 = a1 ^ 2 := by
    have : (a0 * b0) ^ 2 = (a1 * b1) ^ 2 := by
      have : a0 * b0 = -(a1 * b1) := by linarith
      rw [this]; ring
    nlinarith
  have hb1sq : b1 ^ 2 = a0 ^ 2 := by nlinarith
  have key : ∀ s₀ s₁ : ℤ × ℤ, (A (toPlane s₀ + toPlane s₁)) 0 =
      ((s₀ + s₁).1 : ℝ) * a0 + ((s₀ + s₁).2 : ℝ) * b0 ∧
      (A (toPlane s₀ + toPlane s₁)) 1 = ((s₀ + s₁).1 : ℝ) * a1 + ((s₀ + s₁).2 : ℝ) * b1 := by
    intro s₀ s₁
    rw [← R418.toPlane_add]
    exact ⟨frame_apply_toPlane A _ 0, frame_apply_toPlane A _ 1⟩
  have step : ∀ x : ℝ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : ℝ) * x = -|x| := by
    intro x
    by_cases hx : 0 ≤ x
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonneg hx]; simp⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_neg (not_le.mp hx)]; simp⟩
  have unitH : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → IsUnitStep (σ, 0) := by
    rintro σ (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have unitV : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → IsUnitStep (0, σ) := by
    rintro σ (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases lt_trichotomy |a1| |a0| with h | h | h
  · obtain ⟨σ, hσ, hσx⟩ := step a0
    refine ⟨(σ, 0), (σ, 0), unitH σ hσ, unitH σ hσ, by show (0 : ℤ) ≤ σ * σ + 0 * 0; nlinarith [mul_self_nonneg σ], ?_⟩
    rw [(key _ _).1, (key _ _).2]
    simp only [Prod.mk_add_mk, Int.cast_add, Int.cast_zero, add_zero, zero_mul]
    exact west_of_lt h hσx
  · obtain ⟨σ, hσ, hσx⟩ := step a0
    obtain ⟨τ, hτ, hτx⟩ := step b0
    refine ⟨(σ, 0), (0, τ), unitH σ hσ, unitV τ hτ, by simp, ?_⟩
    rw [(key _ _).1, (key _ _).2]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    have hσ' : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases hσ with rfl | rfl <;> simp
    have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by rcases hτ with rfl | rfl <;> simp
    have := diag_cancel c1 c3 hb0sq hb1sq h hσ' hτ' hσx hτx
    simpa using this
  · have hb : |b1| < |b0| := by
      have : b1 ^ 2 < b0 ^ 2 := by
        rw [hb1sq, hb0sq]
        exact sq_lt_sq.2 h
      exact sq_lt_sq.1 this
    obtain ⟨τ, hτ, hτx⟩ := step b0
    refine ⟨(0, τ), (0, τ), unitV τ hτ, unitV τ hτ, by show (0 : ℤ) ≤ 0 * 0 + τ * τ; nlinarith [mul_self_nonneg τ], ?_⟩
    rw [(key _ _).1, (key _ _).2]
    simp only [Prod.mk_add_mk, Int.cast_add, Int.cast_zero, add_zero, zero_mul, zero_add]
    exact west_of_lt hb hτx

end AhlbergHoffman.A2.PartB.Late
