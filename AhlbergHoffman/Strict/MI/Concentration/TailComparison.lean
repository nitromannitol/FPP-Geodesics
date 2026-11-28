/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.ScaleBounds

/-! # Comparing the two asymmetric tails with a clipped finite restriction -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem lower_tail_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y W : Ω → ℝ} {g gM m κ t : ℝ}
    (hYX : ∀ᵐ ω ∂P, Y ω ≤ X ω) (hg : g ≤ gM + κ) (hm : gM ≤ m) :
    P {ω | X ω < g - (κ + t)} ≤
      P {ω | W ω ≠ Y ω} + P {ω | t < |W ω - m|} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hYX] with ω hω hX
  change X ω < g - (κ + t) at hX
  by_cases hW : W ω = Y ω
  · right
    change t < |W ω - m|
    have hab : t < -(W ω - m) := by rw [hW]; linarith only [hX, hω, hg, hm]
    exact hab.trans_le (neg_le_abs _)
  · exact Or.inl hW

theorem upper_tail_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y W Z : Ω → ℝ} {g m δ t : ℝ}
    (hX : ∀ᵐ ω ∂P, X ω ≤ Y ω + Z ω) (hYW : ∀ᵐ ω ∂P, Y ω ≤ W ω)
    (hm : m ≤ g + δ) :
    P {ω | g + δ + 2 * t < X ω} ≤
      P {ω | t < Z ω} + P {ω | t < |W ω - m|} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hX, hYW] with ω hω hYW hX
  change g + δ + 2 * t < X ω at hX
  by_cases hZ : t < Z ω
  · exact Or.inl hZ
  · right
    change t < |W ω - m|
    have hab : t < W ω - m := by linarith only [hX, hω, hYW, hm, not_lt.mp hZ]
    exact hab.trans_le (le_abs_self _)

theorem measure_excess_gt_le {P : Measure Config} {M : ℝ≥0} {z : ℤ × ℤ}
    {γ : Config → grid.Walk 0 z}
    (hi : Integrable (fun ω => (excessCost M ω (γ ω) : ℝ)) P) {t : ℝ} (ht : 0 < t) :
    P {ω | t < (excessCost M ω (γ ω) : ℝ)} ≤
      ENNReal.ofReal ((∫ ω, (excessCost M ω (γ ω) : ℝ) ∂P) / t) := by
  have h := (hi.div_const t).measure_le_integral
    (ae_of_all _ fun ω => div_nonneg (NNReal.coe_nonneg _) ht.le)
    (s := {ω | t < (excessCost M ω (γ ω) : ℝ)}) (fun ω hω => by
      change 1 ≤ (excessCost M ω (γ ω) : ℝ) / t
      rw [le_div_iff₀ ht, one_mul]
      exact hω.le)
  rwa [integral_div] at h

theorem scale_excess_div {a R p : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    R * (a * R ^ (1 / 4 : ℝ)) ^ (1 - p) / R ^ chi1 p =
      a ^ (1 - p) * R ^ (-gamma0 p) := by
  rw [scale_clipping_rate ha hR, mul_div_assoc, ← Real.rpow_sub (zero_lt_one.trans_le hR)]
  congr 2
  unfold chi1 gamma0
  ring

theorem exp_le_rpow_neg_of_bound {c q s B : ℝ} {z : ℤ × ℤ} (hz : z ≠ 0)
    (hbound : ∀ n : ℕ, (n : ℝ) ^ s * exp (-c * (n : ℝ) ^ q) ≤ B) :
    exp (-c * latticeL1 z ^ q) ≤ B * latticeL1 z ^ (-s) := by
  have hR : 0 < latticeL1 z := zero_lt_one.trans_le (one_le_latticeL1 hz)
  have h := hbound (CurvatureVariance.Infra.FPP.l1Dist 0 (Bridge.toVertex z))
  rw [l1Dist_toVertex] at h
  rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
  simpa only [mul_comm] using h

end AhlbergHoffman.Strict.MI
