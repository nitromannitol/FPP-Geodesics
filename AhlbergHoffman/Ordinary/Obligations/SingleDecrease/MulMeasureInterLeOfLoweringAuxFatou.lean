/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Helpers for the inequality (9.1): Fatou after division by `n`

Source: Part I, Section 9.

* `tendsto_div_half_sub`: `(n/2 - m)/n → 1/2`;
* `le_two_mul_of_fatou`: if `S n ≥ c (n/2 - m)` for large `n`, almost everywhere on a measurable set `X` (with `m`
  depending on the point), and `∫_X S n ≤ n K` for all `n`, then `c P(X) ≤ 2 K`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MulMeasureInterLeOfLoweringAux

/-- The proportion `(n/2 - m)/n` of a half of the first `n` steps, minus `m`, tends to `1/2`. -/
theorem tendsto_div_half_sub (m : ℕ) :
    Tendsto (fun n : ℕ => (((n / 2 - m : ℕ) : ℝ)) / n) atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun n : ℕ => 1 / 2 - (1 / 2 + (m : ℝ)) / n) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 + (m : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ ((n / 2 - m : ℕ) : ℝ) + m := by
      exact_mod_cast (by omega : n / 2 ≤ n / 2 - m + m)
    have h3 : (1 / 2 - (1 / 2 + (m : ℝ)) / n) * n = n / 2 - (1 / 2 + m) := by
      field_simp
    rw [h3]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have h1 : ((n / 2 - m : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    linarith

/-- The same limit in `ℝ≥0∞`. -/
theorem tendsto_ennreal_div_half_sub (m : ℕ) :
    Tendsto (fun n : ℕ => ((n / 2 - m : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 (2⁻¹)) := by
  have h := (ENNReal.tendsto_ofReal (tendsto_div_half_sub m))
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [h2] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- **Fatou after division by `n`.** Let `X` be measurable, `S n` measurable and `c ≠ ∞`. If almost everywhere on `X`
there is `m` with `c (n/2 - m) ≤ S n` for all large `n`, and `∫_X S n ≤ n K` for every `n`, then `c P(X) ≤ 2 K`. -/
theorem le_two_mul_of_fatou {α : Type*} [MeasurableSpace α] {P : Measure α} {X : Set α}
    (hX : MeasurableSet X) {S : ℕ → α → ℝ≥0∞} (hS : ∀ n, Measurable (S n)) {c K : ℝ≥0∞} (hc : c ≠ ⊤)
    (hup : ∀ n : ℕ, ∫⁻ ω in X, S n ω ∂P ≤ (n : ℝ≥0∞) * K)
    (hlow : ∀ᵐ ω ∂P, ω ∈ X → ∃ m N : ℕ, ∀ n, N ≤ n → c * ((n / 2 - m : ℕ) : ℝ≥0∞) ≤ S n ω) :
    c * P X ≤ 2 * K := by
  -- the pathwise bound on the liminf of `S n ω / n`
  have hpath : ∀ᵐ ω ∂P, ω ∈ X → c * 2⁻¹ ≤ liminf (fun n : ℕ => S n ω * (n : ℝ≥0∞)⁻¹) atTop := by
    filter_upwards [hlow] with ω hω hωX
    obtain ⟨m, N, hN⟩ := hω hωX
    have hv : Tendsto (fun n : ℕ => c * (((n / 2 - m : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)) atTop (𝓝 (c * 2⁻¹)) :=
      ENNReal.Tendsto.const_mul (tendsto_ennreal_div_half_sub m) (Or.inr hc)
    rw [← hv.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← mul_assoc]
    exact mul_le_mul_left (hN n hn) _
  -- Fatou on `X`
  have hfatou : ∫⁻ ω in X, liminf (fun n : ℕ => S n ω * (n : ℝ≥0∞)⁻¹) atTop ∂P ≤
      liminf (fun n : ℕ => ∫⁻ ω in X, S n ω * (n : ℝ≥0∞)⁻¹ ∂P) atTop :=
    lintegral_liminf_le fun n => (hS n).mul_const _
  have hbound : ∀ n : ℕ, 1 ≤ n → ∫⁻ ω in X, S n ω * (n : ℝ≥0∞)⁻¹ ∂P ≤ K := by
    intro n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [lintegral_mul_const _ (hS n)]
    calc (∫⁻ ω in X, S n ω ∂P) * (n : ℝ≥0∞)⁻¹ ≤ ((n : ℝ≥0∞) * K) * (n : ℝ≥0∞)⁻¹ :=
          mul_le_mul_left (hup n) _
      _ = K := by
          rw [mul_comm (n : ℝ≥0∞) K, mul_assoc, ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n),
            mul_one]
  have hlim : liminf (fun n : ℕ => ∫⁻ ω in X, S n ω * (n : ℝ≥0∞)⁻¹ ∂P) atTop ≤ K := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn using hbound n hn
  have hmain : c * 2⁻¹ * P X ≤ K := by
    calc c * 2⁻¹ * P X = ∫⁻ ω in X, c * 2⁻¹ ∂P := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in X, liminf (fun n : ℕ => S n ω * (n : ℝ≥0∞)⁻¹) atTop ∂P := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' hX]
          exact hpath
      _ ≤ K := hfatou.trans hlim
  calc c * P X = 2 * (c * 2⁻¹ * P X) := by
        rw [mul_comm c 2⁻¹, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          one_mul]
    _ ≤ 2 * K := mul_le_mul_right hmain _

end AhlbergHoffman.Ordinary.MulMeasureInterLeOfLoweringAux
