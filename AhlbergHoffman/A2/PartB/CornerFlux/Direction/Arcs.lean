/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Defs

/-!
# Planar algebra of the direction reduction

The two closed semicircles meet in `{θ, -θ}`, and the flux `rotSlope ℓ` paired with the rotated
vector `planeRot u` is `ℓ u`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

theorem norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

theorem inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem apply_slope (ℓ : Plane →L[ℝ] ℝ) (u : Plane) :
    ℓ u = u 0 * ℓ !₂[1, 0] + u 1 * ℓ !₂[0, 1] := by
  have : u = u 0 • (!₂[1, 0] : Plane) + u 1 • (!₂[0, 1] : Plane) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp

theorem inner_planeRot_rotSlope (ℓ : Plane →L[ℝ] ℝ) (u : Plane) :
    inner ℝ (planeRot u) (rotSlope ℓ) = ℓ u := by
  rw [inner_plane, apply_slope ℓ u]
  simp [planeRot, rotSlope]
  ring

theorem rotSlope_eq_zero {ℓ : Plane →L[ℝ] ℝ} (h : rotSlope ℓ = 0) : ℓ = 0 := by
  have h0 : -ℓ !₂[0, 1] = 0 := by simpa [rotSlope] using congrArg (fun w : Plane => w 0) h
  have h1 : ℓ !₂[1, 0] = 0 := by simpa [rotSlope] using congrArg (fun w : Plane => w 1) h
  ext u
  rw [apply_slope ℓ u, h1]
  simp only [neg_eq_zero] at h0
  simp [h0]

theorem eq_or_eq_neg_of_mem_arcs {θ u : Plane} (hθ : ‖θ‖ = 1) (hu : u ∈ upperArc θ)
    (hl : u ∈ lowerArc θ) : u = θ ∨ u = -θ := by
  have hθ2 := norm_sq_plane θ
  have hu2 := norm_sq_plane u
  rw [hθ] at hθ2
  rw [hu.1] at hu2
  have hin : inner ℝ (planeRot θ) u = 0 := le_antisymm hl.2 hu.2
  rw [inner_plane] at hin
  simp only [planeRot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hin
  have hc : (u 0 * θ 0 + u 1 * θ 1) ^ 2 = 1 := by nlinarith
  have h0 : u 0 = (u 0 * θ 0 + u 1 * θ 1) * θ 0 := by nlinarith
  have h1 : u 1 = (u 0 * θ 0 + u 1 * θ 1) * θ 1 := by nlinarith
  have hm : ((u 0 * θ 0 + u 1 * θ 1) - 1) * ((u 0 * θ 0 + u 1 * θ 1) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hm with h | h
  · left
    have hc1 : u 0 * θ 0 + u 1 * θ 1 = 1 := by linarith
    ext i; fin_cases i
    · simpa [hc1] using h0
    · simpa [hc1] using h1
  · right
    have hc1 : u 0 * θ 0 + u 1 * θ 1 = -1 := by linarith
    ext i; fin_cases i
    · simpa [hc1] using h0
    · simpa [hc1] using h1

end AhlbergHoffman.A2.PartB.CornerFlux
