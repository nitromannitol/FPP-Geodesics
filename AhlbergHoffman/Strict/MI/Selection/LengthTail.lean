/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.PathSum
public import AhlbergHoffman.Strict.MI.Selection.LengthAE

/-! # Polynomial selected-geodesic length tails -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- The exact source length tail, retaining the cheap-path `ε` and exponential rate. -/
theorem exists_selected_length_tail_constants {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞)
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent ⊤ ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m)))
    {γ : (z : ℤ × ℤ) → Config → grid.Walk 0 z}
    (hγ : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, IsSelectedGeodesic ω ⊤ (γ z ω)) :
    ∃ Clen : ℝ, 0 < Clen ∧ ∀ z : ℤ × ℤ, z ≠ 0 → ∀ m : ℕ,
      (4 * meanWeight F / ε) * latticeL1 z ≤ (m : ℝ) →
      P {ω | m ≤ (γ z ω).length} ≤
        ENNReal.ofReal (Clen * latticeL1 z * (m : ℝ) ^ (-p) + Clen * Real.exp (-c * m)) := by
  let K : ℝ := ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F
  let a : ℝ := 2 * K / (ε / 2) ^ p
  have hK : 0 ≤ K := integral_nonneg fun u => Real.rpow_nonneg u.coe_nonneg p
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) hK)
    (Real.rpow_nonneg (by positivity) p)
  have hlenpos : 0 < a + C + 1 := by linarith only [ha, hC]
  have hF := integrable_weight_of_moment hp hMoment
  have hm₁ : 0 ≤ meanWeight F := integral_nonneg fun u => NNReal.coe_nonneg u
  refine ⟨a + C + 1, hlenpos, fun z _ m hm => ?_⟩
  have hR : 0 ≤ latticeL1 z := by unfold latticeL1 planeL1; positivity
  by_cases hm0 : m = 0
  · subst m
    calc
      P {ω | 0 ≤ (γ z ω).length} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (a + C + 1) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith only [ha, hC])
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        exact le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg hlenpos.le hR) (Real.rpow_nonneg (by norm_num) _))
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    let t : ℝ := ε * m / 2
    have ht : 0 < t := by dsimp only [t]; positivity
    obtain ⟨path, hpath, hpathlen⟩ := exists_coordinate_path z
    have hscale : 4 * meanWeight F * latticeL1 z ≤ ε * m := by
      calc
        4 * meanWeight F * latticeL1 z = ((4 * meanWeight F / ε) * latticeL1 z) * ε := by field_simp
        _ ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hm hε.le
        _ = _ := mul_comm _ _
    have hmean : (path.length : ℝ) * meanWeight F ≤ t := by
      rw [hpathlen]
      dsimp only [t]
      have hn := mul_nonneg hR hm₁
      linarith only [hscale, hn]
    have hraw := measure_walkCost_gt_two_mul_le hPF hF path hpath (zero_lt_one.trans hp)
      hp₂ ht hMoment hmean
    have htwot : 2 * t = ε * m := by dsimp only [t]; ring
    rw [htwot, hpathlen] at hraw
    have hfactor : 2 * latticeL1 z * K / t ^ p = a * latticeL1 z * (m : ℝ) ^ (-p) := by
      have htform : t = (ε / 2) * (m : ℝ) := by dsimp only [t]; ring
      rw [htform, Real.mul_rpow (by positivity) hmpos.le, Real.rpow_neg hmpos.le]
      dsimp only [a]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    change P {ω | ε * m < (walkCost ω path : ℝ)} ≤
      ENNReal.ofReal (2 * latticeL1 z * K / t ^ p) at hraw
    rw [hfactor] at hraw
    have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | m ≤ (γ z ω).length} →
        ω ∈ {ω | ε * m < (walkCost ω path : ℝ)} ∪ cheapPathEvent ⊤ ε m := by
      filter_upwards [hγ z] with ω hω hlen
      change m ≤ (γ z ω).length at hlen
      by_cases hcost : ε * m < (walkCost ω path : ℝ)
      · exact Or.inl hcost
      · refine Or.inr ⟨z, γ z ω, hω.1, hlen, ?_⟩
        calc clippedWalkCost ω ⊤ (γ z ω) ≤ clippedWalkCost ω ⊤ path := hω.2.1 path
          _ ≤ (walkCost ω path : ℝ) := clippedWalkCost_le_walkCost ω ⊤ path
          _ ≤ ε * m := not_lt.mp hcost
          _ ≤ ε * (γ z ω).length :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hε.le
    have hterm : 0 ≤ a * latticeL1 z * (m : ℝ) ^ (-p) :=
      mul_nonneg (mul_nonneg ha hR) (Real.rpow_nonneg hmpos.le _)
    have hexp : 0 ≤ C * Real.exp (-c * m) := mul_nonneg hC.le (Real.exp_nonneg _)
    calc
      P {ω | m ≤ (γ z ω).length} ≤
          P ({ω | ε * m < (walkCost ω path : ℝ)} ∪ cheapPathEvent ⊤ ε m) := measure_mono_ae hsub
      _ ≤ P {ω | ε * m < (walkCost ω path : ℝ)} + P (cheapPathEvent ⊤ ε m) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (a * latticeL1 z * (m : ℝ) ^ (-p)) +
          ENNReal.ofReal (C * Real.exp (-c * m)) := add_le_add hraw (hbound m (by omega))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add hterm hexp]
        apply ENNReal.ofReal_le_ofReal
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hmpos.le _)
          apply mul_le_mul_of_nonneg_right _ hR
          linarith only [hC]
        · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          linarith only [ha]

end AhlbergHoffman.Strict.MI
