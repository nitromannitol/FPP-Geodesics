/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir

/-!
# Helpers for the transversal lattice direction

Two compact sets of unit vectors, each on which some linear form is positive, miss a unit vector `u`
(`transversal_exists_unit_not_mem`), and lattice directions come within any `ε` of any unit vector
(`transversal_exists_unitDir_near`).
-/

public section

namespace AhlbergHoffman.A2.EndBoundary

theorem transversal_norm_le_abs_coords (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [hnorm, sq_abs (p 0), sq_abs (p 1), norm_nonneg p,
    abs_nonneg (p 0), abs_nonneg (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

/-- A lattice point within distance `1` of any given plane point. -/
theorem transversal_exists_lattice_near (t : Plane) : ∃ x : ℤ × ℤ, ‖toPlane x - t‖ ≤ 1 := by
  refine ⟨(round (t 0), round (t 1)), ?_⟩
  have h := transversal_norm_le_abs_coords (toPlane (round (t 0), round (t 1)) - t)
  have h0 : |(round (t 0) : ℝ) - t 0| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have h1 : |(round (t 1) : ℝ) - t 1| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  simp only [toPlane] at h ⊢
  simp at h
  linarith

/-- Normalising two vectors that differ by `a - b` moves them by at most `2 ‖a - b‖ / ‖b‖`. -/
theorem transversal_norm_normalize_sub_le {a b : Plane} (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv,
      norm_norm]
    rw [inv_mul_cancel₀ hb'.ne', le_div_iff₀ hb']
    linarith
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
    rw [inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_of_pos (mul_pos ha' hb')]
    field_simp
  rw [h1]
  have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hb']
  linarith

/-- Lattice directions come within any `ε` of any unit vector. -/
theorem transversal_exists_unitDir_near {u : Plane} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℤ × ℤ, z ≠ 0 ∧ ‖unitDir z - u‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε + 2)
  have h2ε : 0 < 2 / ε := by positivity
  have hN2 : (2 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set t : Plane := (N : ℝ) • u with ht
  have htn : ‖t‖ = N := by
    rw [ht, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hN0]
  have htne : t ≠ 0 := by
    intro h
    rw [h, norm_zero] at htn
    linarith
  obtain ⟨x, hx⟩ := transversal_exists_lattice_near t
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    rw [hx0] at hx
    have : toPlane (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp [toPlane]
    rw [this, zero_sub, norm_neg, htn] at hx
    linarith
  · have hb : ‖t‖⁻¹ • t = u := by
      rw [htn, ht, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
    have h := transversal_norm_normalize_sub_le (a := toPlane x) htne
    rw [hb, htn] at h
    unfold unitDir
    refine lt_of_le_of_lt h ?_
    rw [div_lt_iff₀ hN0]
    have hlt : 2 / ε < N := by linarith
    rw [div_lt_iff₀ hε] at hlt
    nlinarith [hx, norm_nonneg (toPlane x - t)]

/-- Two sets on which linear forms are positive do not cover the unit circle. -/
theorem transversal_exists_unit_not_mem (K₁ K₂ : Set Plane)
    (hp₁ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₁, 0 < ρ v)
    (hp₂ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₂, 0 < ρ v) :
    ∃ u : Plane, ‖u‖ = 1 ∧ u ∉ K₁ ∧ u ∉ K₂ := by
  obtain ⟨ρ₁, h₁⟩ := hp₁
  obtain ⟨ρ₂, h₂⟩ := hp₂
  have hker : LinearMap.ker (ρ₁ : Plane →ₗ[ℝ] ℝ) ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨v, hvker, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hvρ : ρ₁ v = 0 := hvker
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u : Plane := ‖v‖⁻¹ • v with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have hρu : ρ₁ u = 0 := by rw [hu, map_smul, hvρ, smul_zero]
  have hu1 : u ∉ K₁ := fun h => by have := h₁ u h; linarith
  have hu1' : -u ∉ K₁ := fun h => by have := h₁ (-u) h; rw [map_neg, hρu] at this; linarith
  by_cases hu2 : u ∈ K₂
  · refine ⟨-u, by rw [norm_neg, hun], hu1', fun h => ?_⟩
    have a := h₂ u hu2
    have b := h₂ (-u) h
    rw [map_neg] at b
    linarith
  · exact ⟨u, hun, hu1, hu2⟩

end AhlbergHoffman.A2.EndBoundary
