/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.AllPairs.FiniteBox
public import AhlbergHoffman.Strict.MI.AllPairs.VertexTail
public import AhlbergHoffman.Strict.MI.AllPairs.Expectation

/-!
# Assembly of the all-pairs lower deficit from the vertex lower tail

The only analytic input is the lower half of the single-pair tail bound; the box union, graph
transfer, integrability and expectation estimate are proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.AllPairs

theorem enlarged_box_size_le {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 1 ≤ b) :
    (((2 * (⌈(n : ℝ) ^ b⌉₊ + 1) + 1 : ℕ) : ℝ) ^ 4) ≤
      2401 * (n : ℝ) ^ (4 * b + 4) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := (zero_lt_one.trans_le hn1).le
  have hpow : 1 ≤ (n : ℝ) ^ b := Real.one_le_rpow hn1 (by linarith only [hb])
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg hn0 b)).le
  have hside : ((2 * (⌈(n : ℝ) ^ b⌉₊ + 1) + 1 : ℕ) : ℝ) ≤ 7 * (n : ℝ) ^ b := by
    push_cast
    linarith only [hceil, hpow]
  calc (((2 * (⌈(n : ℝ) ^ b⌉₊ + 1) + 1 : ℕ) : ℝ) ^ 4)
      ≤ (7 * (n : ℝ) ^ b) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hside 4
    _ = 2401 * (n : ℝ) ^ (4 * b) := by
      rw [mul_pow, show (7 : ℝ) ^ 4 = 2401 by norm_num]
      congr 1
      rw [← Real.rpow_natCast ((n : ℝ) ^ b) 4, ← Real.rpow_mul hn0]
      congr 1
      ring
    _ ≤ 2401 * (n : ℝ) ^ (4 * b + 4) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)

/-- A polynomial times a stretched exponential tends to zero on natural scales. -/
theorem tendsto_polynomial_stretchedExp (D a : ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => D * (n : ℝ) ^ a * Real.exp (-c * (n : ℝ) ^ γ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / γ) c hc).comp
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)
  have heq : ∀ n : ℕ, ((n : ℝ) ^ γ) ^ (a / γ) = (n : ℝ) ^ a := by
    intro n
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  have h' := h.const_mul D
  simpa only [Function.comp_apply, heq, mul_zero, mul_assoc] using h'

/-- Conditional only on the uniform, shape-centered vertex lower tail. -/
theorem miAllPairsLower_of_vertex_lower_tail {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (μ : PlaneNorm) {p : ℝ} (hp : 1 < p)
    (htail : ∀ β : ℝ, chi p < β → β < 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
        P {ω | (passageTime ω 0 z : ℝ) < μ.1 (toPlane z) - latticeL1 z ^ β} ≤
          ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ)))) :
    MIAllPairsLower P μ p := by
  intro b C₀ α hb hC₀ hαχ hα1
  have hχ := Rate.chi_pos hp
  have hα : 0 < α := hχ.trans hαχ
  let β := (chi p + α) / 2
  have hβχ : chi p < β := by dsimp [β]; linarith only [hαχ]
  have hβα : β < α := by dsimp [β]; linarith only [hαχ]
  obtain ⟨C, c, hC, hc, htail⟩ := htail β hβχ (hβα.trans hα1)
  have hscale := vertex_lower_tail_at_scale hP μ hα (hχ.trans hβχ).le hβα hC.le hc hC₀ htail
  let D : ℝ := 2401 * C
  have hD : 0 < D := mul_pos (by norm_num) hC
  have hrem := tendsto_polynomial_stretchedExp (muMax μ * C₀ * D) (4 * b + 5) hc
    (show 0 < α / 8 by positivity)
  have hrem1 := hrem.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hscale.and (hrem1.and (eventually_ge_atTop 1)))
  refine ⟨D, c, hD, hc, max n₀ 1, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨hvertex, hremn, hn1⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1'
  have hN : (n : ℝ) ^ b + 1 ≤ ((⌈(n : ℝ) ^ b⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact add_le_add (Nat.le_ceil _) le_rfl
  have hprob := measure_allPairsEvent_le μ n b C₀ (Real.rpow_nonneg hn0.le _) hN
    (ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ (α / 8))))
    (fun u _ v _ huv => hvertex u v huv)
  have hprob' : P {ω | ∃ xy : MetricGraphPairs n b C₀,
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
        μ.1 (xy.val.2.val - xy.val.1.val) - (n : ℝ) ^ α - 2 * muMax μ} ≤
      ENNReal.ofReal (D * (n : ℝ) ^ (4 * b + 4) * Real.exp (-c * (n : ℝ) ^ (α / 8))) := by
    refine hprob.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ (2401 * (n : ℝ) ^ (4 * b + 4)) *
        (C * Real.exp (-c * (n : ℝ) ^ (α / 8))) :=
          mul_le_mul_of_nonneg_right (enlarged_box_size_le hn1 hb) (by positivity)
      _ = _ := by dsimp [D]; ring
  refine ⟨hprob', integrable_allPairsLowerDeficit μ n b (by linarith only [hC₀]), ?_⟩
  have hM := muMax_nonneg μ
  have hC₀0 : 0 ≤ C₀ := by linarith only [hC₀]
  have hreal := ENNReal.toReal_mono (by finiteness) hprob'
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have he := integral_allPairsLowerDeficit_le (P := P) μ n b hC₀0 (Real.rpow_nonneg hn0.le α)
  have hbound := mul_le_mul_of_nonneg_left hreal
    (show 0 ≤ muMax μ * C₀ * n by positivity)
  have heq : (muMax μ * C₀ * n) *
      (D * (n : ℝ) ^ (4 * b + 4) * Real.exp (-c * (n : ℝ) ^ (α / 8))) =
      (muMax μ * C₀ * D) * (n : ℝ) ^ (4 * b + 5) * Real.exp (-c * (n : ℝ) ^ (α / 8)) := by
    have hpow : (n : ℝ) * (n : ℝ) ^ (4 * b + 4) = (n : ℝ) ^ (4 * b + 5) := by
      calc (n : ℝ) * (n : ℝ) ^ (4 * b + 4) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (4 * b + 4) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
    calc _ = (muMax μ * C₀ * D) * ((n : ℝ) * (n : ℝ) ^ (4 * b + 4)) *
        Real.exp (-c * (n : ℝ) ^ (α / 8)) := by ring
      _ = _ := by rw [hpow]
  rw [heq] at hbound
  have hone : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1' hα.le
  linarith only [he, hbound, hremn, hone]

/-- The full single-pair assertion supplies the preceding theorem's lower-tail input. -/
theorem miAllPairsLower_of_miSinglePair {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (μ : PlaneNorm) {p : ℝ} (hp : 1 < p) (h : MISinglePair P μ p) :
    MIAllPairsLower P μ p := by
  apply miAllPairsLower_of_vertex_lower_tail hP μ hp
  intro β hβ hβ1
  obtain ⟨C, c, Cβ, hC, hc, _, htail⟩ := h β hβ hβ1
  exact ⟨C, c, hC, hc, fun z hz => (htail z hz).1⟩

end AhlbergHoffman.Strict.AllPairs
