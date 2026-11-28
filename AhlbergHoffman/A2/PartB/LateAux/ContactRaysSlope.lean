/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Planar.DigitalWest

/-! # The slope of the turned ray: a digital west ray followed by a steeper digital line -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set Filter

/-- A slope `α'` for which the lattice combination points strictly into the open southwest
quadrant of the frame. -/
theorem exists_turn_slope (A : Plane ≃ₗᵢ[ℝ] Plane) {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1)
    (hy : σy = 1 ∨ σy = -1) {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc0 : 2 / 3 ≤ c)
    (hu0 : (1 - α) * (σx * frameX A 0) + α * (σy * frameY A 0) = -c)
    (hu1 : (1 - α) * (σx * frameX A 1) + α * (σy * frameY A 1) = 0)
    (hE : (σx : ℝ) * frameX A 1 < 0 ∨ (σy : ℝ) * frameY A 1 < 0) :
    ∃ α' : ℝ, 0 ≤ α' ∧ α' ≤ 1 ∧ (1 - α') * (σx * frameX A 0) + α' * (σy * frameY A 0) < 0 ∧
      (1 - α') * (σx * frameX A 1) + α' * (σy * frameY A 1) < 0 := by
  obtain ⟨c1, c2, c3⟩ := frame_columns' A
  have hx2 : (σx : ℝ) ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
  have hy2 : (σy : ℝ) ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hxa : (σx * frameX A 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (frameX A 1)]
  have hya : (σy * frameY A 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (frameY A 1)]
  rcases hE with h | h
  · refine ⟨3 * α / 4, by positivity, by linarith, ?_, ?_⟩
    · nlinarith [sq_nonneg (σx * frameX A 0 + 1)]
    · nlinarith
  · refine ⟨3 * α / 4 + 1 / 4, by positivity, by linarith, ?_, ?_⟩
    · nlinarith [sq_nonneg (σy * frameY A 0 + 1)]
    · nlinarith

/-- The slope function of the turned ray: slope `α` for `K` steps, then slope `α'`. -/
noncomputable def turnSlope (α α' : ℝ) (K : ℕ) (n : ℕ) : ℝ :=
  α * ((min n K : ℕ) : ℝ) + α' * ((n - K : ℕ) : ℝ)

theorem turnSlope_digital {α α' : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (h0' : 0 ≤ α') (h1' : α' ≤ 1)
    (K : ℕ) : DigitalSlope (turnSlope α α' K) := by
  refine ⟨by simp [turnSlope], fun n => ?_, fun n => ?_⟩ <;>
  · rcases lt_or_ge n K with h | h
    · have e1 : min (n + 1) K = n + 1 := by omega
      have e2 : min n K = n := by omega
      have e3 : n + 1 - K = 0 := by omega
      have e4 : n - K = 0 := by omega
      simp only [turnSlope, e1, e2, e3, e4]; push_cast; nlinarith
    · have e1 : min (n + 1) K = K := by omega
      have e2 : min n K = K := by omega
      have e3 : n + 1 - K = (n - K) + 1 := by omega
      simp only [turnSlope, e1, e2, e3]; push_cast; nlinarith

/-- Displacement bound of a digital path. -/
theorem norm_digitalPath_le {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1) (hy : σy = 1 ∨ σy = -1)
    {g : ℕ → ℝ} (h : DigitalSlope g) (z : ℤ × ℤ) (n : ℕ) :
    ‖toPlane (digitalPath z σx σy g n)‖ ≤ ‖toPlane z‖ + n := by
  set x : Plane := toPlane (digitalPath z σx σy g n) - toPlane z with hxdef
  have hx0 : x 0 = (((n : ℝ) - ⌊g n⌋₊) * σx) := by
    simp [hxdef, toPlane, digitalPath]
  have hx1 : x 1 = ((⌊g n⌋₊ : ℝ) * σy) := by
    simp [hxdef, toPlane, digitalPath]
  have hfl : (⌊g n⌋₊ : ℝ) ≤ n := by exact_mod_cast h.floor_le n
  have habs : ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) → ∀ t : ℝ, |t * σ| = |t| := by
    intro σ hσ t; rcases hσ with rfl | rfl <;> simp
  have hb := norm_le_abs_add x
  rw [hx0, hx1, habs hx, habs hy, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at hb
  have : ‖toPlane (digitalPath z σx σy g n)‖ ≤ ‖toPlane z‖ + ‖x‖ := by
    calc _ = ‖toPlane z + x‖ := by rw [hxdef]; abel_nf
      _ ≤ _ := norm_add_le _ _
  linarith

end AhlbergHoffman.A2.PartB.Late
