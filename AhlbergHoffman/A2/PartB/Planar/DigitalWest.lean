/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Planar.DigitalData

/-! # The digital west ray of a frame -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set Filter

/-- The fractional part `g n - ⌊g n⌋` lies in `[0, 1)`. -/
theorem frac_mem {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) :
    0 ≤ g n - ⌊g n⌋₊ ∧ g n - ⌊g n⌋₊ < 1 := by
  refine ⟨by linarith [Nat.floor_le (h.nonneg n)], by linarith [Nat.lt_floor_add_one (g n)]⟩

/-- A simple lattice ray from `z` within the band around the `A`-west half-line from `z`, with the
single direction `A`-west. -/
theorem exists_digital_west_ray (A : Plane ≃ₗᵢ[ℝ] Plane) (z : ℤ × ℤ) :
    ∃ S : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice S ∧ S 0 = z ∧
      dir S = {A.symm (EuclideanSpace.single 0 (-1))} ∧
      ∀ k, (A (toPlane (S k))) 0 ≤ (A (toPlane z)) 0 + 1 ∧
        |(A (toPlane (S k))) 1 - (A (toPlane z)) 1| ≤ 3 / 2 := by
  obtain ⟨σx, σy, hx, hy, α, c, hα0, hα1, hc0, hc1, hu0, hu1, -⟩ := exists_west_data A
  set g : ℕ → ℝ := fun n => α * n with hg
  have hgs : DigitalSlope g :=
    ⟨by simp [hg], fun n => by simp only [hg]; push_cast; linarith only [hα0],
      fun n => by simp only [hg]; push_cast; linarith only [hα1]⟩
  have hray := isRay_digitalPath (z := z) hx hy hgs
  set S := digitalPath z σx σy g with hS
  have key : ∀ n : ℕ,
      (A (toPlane (S n))) 0 = (A (toPlane z)) 0 - c * n +
        (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) ∧
      (A (toPlane (S n))) 1 = (A (toPlane z)) 1 +
        (g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1) := by
    intro n
    have e0 := frame_digitalPath A z σx σy g n 0
    have e1 := frame_digitalPath A z σx σy g n 1
    simp only [hg] at e0 e1 ⊢
    constructor
    · rw [hS, e0]; linear_combination (n : ℝ) * hu0
    · rw [hS, e1]; linear_combination (n : ℝ) * hu1
  refine ⟨S, hray, digitalPath_zero z σx σy hgs, ?_, ?_⟩
  · set w : Plane := A.symm (EuclideanSpace.single 0 (-1)) with hw
    have hAw : A w = EuclideanSpace.single 0 (-1) := by simp [hw]
    have hwn : ‖w‖ = 1 := by
      rw [hw, A.symm.norm_map]; simp
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hwn; simp at hwn
    have := dir_eq_of_approx (S := S) hray hw0
      (C := |(A (toPlane z)) 0| + |(A (toPlane z)) 1| + 3)
      (by positivity) ?_
    · rwa [hwn, inv_one, one_smul] at this
    · intro n
      refine ⟨c * n, by positivity, ?_⟩
      have hn : ‖toPlane (S n) - (c * n) • w‖ =
          ‖A (toPlane (S n)) - (c * n) • EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)‖ := by
        rw [← A.norm_map, map_sub, map_smul, hAw]
      rw [hn]
      refine (norm_le_abs_add _).trans ?_
      obtain ⟨k0, k1⟩ := key n
      obtain ⟨f0, f1⟩ := frac_mem hgs n
      have r0 := abs_frame_remainder_le A hx hy 0
      have r1 := abs_frame_remainder_le A hx hy 1
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        ite_true, Fin.isValue, one_ne_zero, ite_false, mul_zero, mul_neg, mul_one, sub_zero]
      rw [k0, k1]
      have b0 : |(g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0)| ≤ 3 / 2 := by
        rw [abs_mul, abs_of_nonneg f0]
        exact (mul_le_of_le_one_left (abs_nonneg _) f1.le).trans r0
      have b1 : |(g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1)| ≤ 3 / 2 := by
        rw [abs_mul, abs_of_nonneg f0]
        exact (mul_le_of_le_one_left (abs_nonneg _) f1.le).trans r1
      have t0 := abs_add_le ((A (toPlane z)) 0) ((g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0))
      have t1 := abs_add_le ((A (toPlane z)) 1) ((g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1))
      have e : (A (toPlane z)) 0 - c * n + (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) -
          -(c * n) = (A (toPlane z)) 0 + (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) := by
        ring
      rw [e]
      linarith
  · intro k
    obtain ⟨k0, k1⟩ := key k
    obtain ⟨f0, f1⟩ := frac_mem hgs k
    have r0 := abs_frame_remainder_le A hx hy 0
    have r1 := abs_frame_remainder_le A hx hy 1
    have b0 : (g k - ⌊g k⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) ≤ 3 / 2 := by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.1 r0).2 f0, f1]
    have b1 : |(g k - ⌊g k⌋₊) * ((σx * frameX A 1) - σy * frameY A 1)| ≤ 3 / 2 := by
      rw [abs_mul, abs_of_nonneg f0]
      exact (mul_le_of_le_one_left (abs_nonneg _) f1.le).trans r1
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hS, digitalPath_zero z σx σy hgs]; linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [k0]
        linarith only [b0, this, mul_le_mul_of_nonneg_right hc0 (Nat.cast_nonneg k)]
    · rw [k1]; simpa using b1

end AhlbergHoffman.A2.PartB.Late
