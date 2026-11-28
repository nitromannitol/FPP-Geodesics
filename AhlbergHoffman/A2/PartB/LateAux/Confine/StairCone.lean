/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.StairDirection

/-! # A westward staircase stays away from a cone neighbourhood -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set

private theorem cone_translate {c x y P Q u : ℝ} (hc : |c| ≤ 1) (hu : 0 ≤ u)
    (hd : P + |Q| < 0) (hcone : c * |y| ≤ x) :
    c * |y - u * Q| ≤ x - u * P := by
  have h1 : |u * Q| = u * |Q| := by rw [abs_mul, abs_of_nonneg hu]
  have h2 : |c| * |u * Q| ≤ u * (-P) := by
    rw [h1]
    have : |c| * |Q| ≤ |Q| := by
      calc |c| * |Q| ≤ 1 * |Q| := by gcongr
        _ = |Q| := one_mul _
    nlinarith [abs_nonneg Q]
  rcases le_total 0 c with hc0 | hc0
  · rw [abs_of_nonneg hc0] at h2
    have : |y - u * Q| ≤ |y| + |u * Q| := abs_sub _ _
    nlinarith
  · rw [abs_of_nonpos hc0] at h2
    have : |y| ≤ |y - u * Q| + |u * Q| := by
      have := abs_sub_abs_le_abs_sub y (y - u * Q)
      have e : y - (y - u * Q) = u * Q := by ring
      rw [e] at this
      have := abs_sub_abs_le_abs_sub (y - u * Q) y
      have := abs_sub_comm y (y - u * Q)
      linarith [abs_add_le (y - u * Q) (u * Q), show y = (y - u * Q) + u * Q by ring]
    nlinarith

/-- Moving the base point along the staircase never brings it within `m` of the cone when the
start is farther than `m + 1`. -/
theorem stair_not_near_cone (A : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : |c| ≤ 1)
    {s₀ s₁ : ℤ × ℤ} (h₀ : IsUnitStep s₀) (h₁ : IsUnitStep s₁)
    (hd : (A (toPlane s₀ + toPlane s₁)) 0 + |(A (toPlane s₀ + toPlane s₁)) 1| < 0)
    {m : ℕ} {z v : ℤ × ℤ}
    (hfar : ∀ p : Plane, c * |(A p) 1| ≤ (A p) 0 → (m : ℝ) + 1 < ‖toPlane (z - v) - p‖)
    (k : ℕ) :
    ∀ p : Plane, c * |(A p) 1| ≤ (A p) 0 → (m : ℝ) < ‖toPlane (stairRay z s₀ s₁ k - v) - p‖ := by
  intro p hp
  by_contra hle
  replace hle := not_lt.mp hle
  set d : Plane := toPlane s₀ + toPlane s₁ with hdef
  set t : ℝ := ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / 2 with htdef
  obtain ⟨ht0, ht1⟩ := stair_coeff_bounds k
  set p' : Plane := p - ((k : ℝ) / 2) • d with hp'
  have hcone : c * |(A p') 1| ≤ (A p') 0 := by
    have e0 : (A p') 0 = (A p) 0 - ((k : ℝ) / 2) * (A d) 0 := by
      simp [hp']
    have e1 : (A p') 1 = (A p) 1 - ((k : ℝ) / 2) * (A d) 1 := by
      simp [hp']
    rw [e0, e1]
    exact cone_translate hc (by positivity) hd hp
  have hpos : toPlane (stairRay z s₀ s₁ k - v) =
      toPlane (z - v) + ((k : ℝ) / 2) • d + t • (toPlane s₀ - toPlane s₁) := by
    rw [R418.toPlane_sub, toPlane_stairRay, R418.toPlane_sub]
    module
  have hnorm : ‖t • (toPlane s₀ - toPlane s₁)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have : ‖toPlane s₀ - toPlane s₁‖ ≤ 2 := by
      calc ‖toPlane s₀ - toPlane s₁‖ ≤ ‖toPlane s₀‖ + ‖toPlane s₁‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_toPlane_of_unitStep h₀, norm_toPlane_of_unitStep h₁]; norm_num
    nlinarith [norm_nonneg (toPlane s₀ - toPlane s₁)]
  have hz := hfar p' hcone
  have heq : toPlane (z - v) - p' = (toPlane (stairRay z s₀ s₁ k - v) - p) -
      t • (toPlane s₀ - toPlane s₁) := by
    rw [hpos, hp']; module
  rw [heq] at hz
  have := norm_sub_le (toPlane (stairRay z s₀ s₁ k - v) - p) (t • (toPlane s₀ - toPlane s₁))
  linarith

/-- Along the staircase the frame coordinates run off to the west linearly. -/
theorem stair_west_bound (A : Plane ≃ₗᵢ[ℝ] Plane) {s₀ s₁ : ℤ × ℤ}
    (hd : (A (toPlane s₀ + toPlane s₁)) 0 + |(A (toPlane s₀ + toPlane s₁)) 1| < 0)
    (z : ℤ × ℤ) :
    ∃ B κ : ℝ, 0 < κ ∧ ∀ k : ℕ,
      (A (toPlane (stairRay z s₀ s₁ k))) 0 + |(A (toPlane (stairRay z s₀ s₁ k))) 1| ≤
        B - κ * k := by
  set d : Plane := toPlane s₀ + toPlane s₁ with hdef
  set r : Plane := A (toPlane s₀ - toPlane s₁) with hr
  refine ⟨(A (toPlane z)) 0 + |(A (toPlane z)) 1| + (|r 0| + |r 1|) / 2,
    -((A d) 0 + |(A d) 1|) / 2, by linarith, ?_⟩
  intro k
  obtain ⟨ht0, ht1⟩ := stair_coeff_bounds k
  set t : ℝ := ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / 2 with htdef
  have e : A (toPlane (stairRay z s₀ s₁ k)) =
      A (toPlane z) + ((k : ℝ) / 2) • A d + t • r := by
    rw [toPlane_stairRay, map_add, map_add, map_smul, map_smul, hr]
  have e0 : (A (toPlane (stairRay z s₀ s₁ k))) 0 =
      (A (toPlane z)) 0 + ((k : ℝ) / 2) * (A d) 0 + t * r 0 := by
    rw [e]; simp
  have e1 : (A (toPlane (stairRay z s₀ s₁ k))) 1 =
      (A (toPlane z)) 1 + ((k : ℝ) / 2) * (A d) 1 + t * r 1 := by
    rw [e]; simp
  rw [e0, e1]
  have hk : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have h1 : |(A (toPlane z)) 1 + ((k : ℝ) / 2) * (A d) 1 + t * r 1| ≤
      |(A (toPlane z)) 1| + ((k : ℝ) / 2) * |(A d) 1| + t * |r 1| := by
    calc _ ≤ |(A (toPlane z)) 1 + ((k : ℝ) / 2) * (A d) 1| + |t * r 1| := abs_add_le _ _
      _ ≤ (|(A (toPlane z)) 1| + |((k : ℝ) / 2) * (A d) 1|) + |t * r 1| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg ht0]
  have h2 : t * r 0 ≤ t * |r 0| := by gcongr; exact le_abs_self _
  have h3 : t * |r 0| ≤ |r 0| / 2 := by nlinarith [abs_nonneg (r 0)]
  have h4 : t * |r 1| ≤ |r 1| / 2 := by nlinarith [abs_nonneg (r 1)]
  nlinarith

end AhlbergHoffman.A2.PartB.Late
