/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate estimates from straight velocities

Two opposite velocity limits put the entire lattice line inside any prescribed positive-width
cone about its asymptotic axis, with a finite additive error.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Axis

/-- The first coordinate of the scaled velocity limit. -/
theorem tendsto_scaled_fst {g : ℕ → ℤ × ℤ} {V : Plane}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (g n)) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((g n).1 : ℝ)) atTop (𝓝 (V 0)) := by
  simpa [Function.comp_def, toPlane, PiLp.smul_apply] using
    ((PiLp.continuous_apply 2 _ 0).tendsto V).comp h

/-- The second coordinate of the scaled velocity limit. -/
theorem tendsto_scaled_snd {g : ℕ → ℤ × ℤ} {V : Plane}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (g n)) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((g n).2 : ℝ)) atTop (𝓝 (V 1)) := by
  simpa [Function.comp_def, toPlane, PiLp.smul_apply] using
    ((PiLp.continuous_apply 2 _ 1).tendsto V).comp h

/-- Multiplying a positive scaled limit back by the scale gives divergence to `+∞`. -/
theorem tendsto_atTop_of_scaled_pos {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f n) atTop (𝓝 a)) :
    Tendsto f atTop atTop := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos ha h
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Multiplying a negative scaled limit back by the scale gives divergence to `-∞`. -/
theorem tendsto_atBot_of_scaled_neg {f : ℕ → ℝ} {a : ℝ} (ha : a < 0)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f n) atTop (𝓝 a)) :
    Tendsto f atTop atBot := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_neg ha h
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- Absolute values commute with scaling by the nonnegative reciprocal of a natural number. -/
theorem tendsto_scaled_abs {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * |f n|) atTop (𝓝 |a|) := by
  simpa only [abs_mul, abs_inv, Nat.abs_cast] using h.abs

/-- A sequence with a strictly negative scaled limit is bounded above, including its initial terms. -/
theorem exists_bound_of_scaled_neg {f : ℕ → ℝ} {a : ℝ} (ha : a < 0)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f n) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, f n ≤ C := by
  obtain ⟨N, hN⟩ := ((h.eventually (gt_mem_nhds ha)).and
    (eventually_ge_atTop (1 : ℕ))).exists_forall_of_atTop
  let C := ∑ k ∈ Finset.range N, |f k|
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => abs_nonneg (f k)
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n < N
  · exact (le_abs_self (f n)).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_range.2 hn))
  · have h1 := hN n (by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h1.2
    have hneg : f n < 0 := by
      by_contra hnneg
      exact (not_lt_of_ge (mul_nonneg (inv_nonneg.2 hnpos.le)
        (le_of_not_gt hnneg))) h1.1
    exact hneg.le.trans hC

/-- An arbitrarily narrow linear band contains a sequence with nonzero horizontal velocity. -/
theorem exists_band_of_scaled_limits {x y : ℕ → ℝ} {a s ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε)
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * x n) atTop (𝓝 a))
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * y n) atTop (𝓝 (s * a))) :
    ∃ C : ℝ, ∀ n, |y n - s * x n| ≤ ε * |x n| + C := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (y n - s * x n)) atTop (𝓝 0) := by
    convert hy.sub (hx.const_mul s) using 1
    · funext n
      ring
    · simp only [sub_self]
  have hl : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (|y n - s * x n| - ε * |x n|)) atTop (𝓝 (-(ε * |a|))) := by
    convert (tendsto_scaled_abs hd).sub ((tendsto_scaled_abs hx).const_mul ε) using 1
    · funext n
      ring
    · simp only [abs_zero, zero_sub]
  obtain ⟨C, hC⟩ := exists_bound_of_scaled_neg (neg_neg_of_pos
    (mul_pos hε (abs_pos.2 ha))) hl
  exact ⟨C, fun n => by have := hC n; linarith only [this]⟩

/-- Both opposite velocity limits give one band containing every vertex of the integer-indexed line. -/
theorem exists_band_of_velocity {ℓ : ℤ → ℤ × ℤ} {V : Plane} (hV : V 0 ≠ 0)
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-V)))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ n : ℤ,
      |((ℓ n).2 : ℝ) - (V 1 / V 0) * (ℓ n).1| ≤ ε * |((ℓ n).1 : ℝ)| + C := by
  have hsf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((ℓ n).2 : ℝ))
      atTop (𝓝 ((V 1 / V 0) * V 0)) := by
    rw [div_mul_cancel₀ _ hV]
    exact tendsto_scaled_snd hf
  have hsb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((ℓ (-(n : ℤ))).2 : ℝ))
      atTop (𝓝 ((V 1 / V 0) * (-V 0))) := by
    rw [mul_neg, div_mul_cancel₀ _ hV]
    exact tendsto_scaled_snd hb
  obtain ⟨Cf, hCf⟩ := exists_band_of_scaled_limits hV hε (tendsto_scaled_fst hf) hsf
  obtain ⟨Cb, hCb⟩ := exists_band_of_scaled_limits (neg_ne_zero.2 hV) hε
    (tendsto_scaled_fst hb) hsb
  refine ⟨max Cf Cb, fun n => ?_⟩
  rcases le_total 0 n with hn | hn
  · have h := hCf n.toNat
    rw [Int.toNat_of_nonneg hn] at h
    exact h.trans (add_le_add_right (le_max_left _ _) _)
  · have h := hCb (-n).toNat
    rw [Int.toNat_of_nonneg (neg_nonneg.2 hn), neg_neg] at h
    exact h.trans (add_le_add_right (le_max_right _ _) _)

end AhlbergHoffman.A2.PartC.Axis
