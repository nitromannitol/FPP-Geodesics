/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.AllPairs.Geometry
public import AhlbergHoffman.Strict.MI.MetricGraph.Measurable

/-!
# Integrability and expectation of the simultaneous lower deficit

The deterministic bound is linear in the tested distance; the exceptional probability is the
single all-pairs failure event. Integrability is established before using real expectations.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.AllPairs

theorem nonempty_pairs (n : ℕ) (b : ℝ) {C₀ : ℝ} (hC : 0 ≤ C₀) :
    Nonempty (MetricGraphPairs n b C₀) := by
  refine ⟨⟨(MetricGraph.vertex 0, MetricGraph.vertex 0), ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> simpa [MetricGraph.vertex, toPlane] using Real.rpow_nonneg (Nat.cast_nonneg n) b
  · intro i
    fin_cases i <;> simpa [MetricGraph.vertex, toPlane] using Real.rpow_nonneg (Nat.cast_nonneg n) b
  · simpa [planeL1] using mul_nonneg hC (Nat.cast_nonneg n)

theorem allPairsLowerDeficit_nonneg (μ : PlaneNorm) (ω : Config) (n : ℕ) (b : ℝ)
    {C₀ : ℝ} (hC : 0 ≤ C₀) : 0 ≤ allPairsLowerDeficit μ ω n b C₀ := by
  obtain ⟨xy⟩ := nonempty_pairs n b hC
  exact (le_max_right _ _).trans
    (le_ciSup (MetricGraph.bddAbove_pairDeficits μ ω n b C₀) xy)

theorem allPairsLowerDeficit_le (μ : PlaneNorm) (ω : Config) (n : ℕ) (b : ℝ)
    {C₀ : ℝ} (hC : 0 ≤ C₀) : allPairsLowerDeficit μ ω n b C₀ ≤ muMax μ * C₀ * n := by
  have hM := muMax_nonneg μ
  let : Nonempty (MetricGraphPairs n b C₀) := nonempty_pairs n b hC
  apply ciSup_le
  intro xy
  have hmu := (seminorm_le_muMax μ (xy.val.2.val - xy.val.1.val)).trans
    (mul_le_mul_of_nonneg_left xy.property.2.2 (muMax_nonneg μ))
  have hT : 0 ≤ (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) := NNReal.coe_nonneg _
  apply max_le
  · linarith only [hmu, hT]
  · positivity

theorem integrable_allPairsLowerDeficit {P : Measure Config} [IsFiniteMeasure P]
    (μ : PlaneNorm) (n : ℕ) (b : ℝ) {C₀ : ℝ} (hC : 0 ≤ C₀) :
    Integrable (fun ω => allPairsLowerDeficit μ ω n b C₀) P := by
  apply (integrable_const (muMax μ * C₀ * n)).mono'
    (MetricGraph.measurable_allPairsLowerDeficit μ n b C₀).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (allPairsLowerDeficit_nonneg μ ω n b hC)]
  exact allPairsLowerDeficit_le μ ω n b hC

/-- A bounded nonnegative random variable is controlled by its one exceptional event. -/
theorem integral_le_threshold_add_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {a B : ℝ} (ha : 0 ≤ a) (h0 : ∀ ω, 0 ≤ f ω) (hbound : ∀ ω, f ω ≤ B) :
    (∫ ω, f ω ∂P) ≤ a + B * (P {ω | a < f ω}).toReal := by
  let A := {ω | a < f ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hfi : Integrable f P := (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 ω)] using hbound ω)
  have hAi : Integrable (A.indicator (fun _ : Ω => B)) P := (integrable_const B).indicator hA
  have hpoint : ∀ ω, f ω ≤ a + A.indicator (fun _ : Ω => B) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      exact (hbound ω).trans (le_add_of_nonneg_left ha)
    · rw [indicator_of_notMem hω, add_zero]
      exact le_of_not_gt hω
  have h := integral_mono hfi ((integrable_const a).add hAi) hpoint
  rw [integral_add' (integrable_const a) hAi, integral_const, probReal_univ, one_smul,
    integral_indicator_const B hA] at h
  simpa only [smul_eq_mul, measureReal_def, mul_comm] using h

/-- The expectation corollary of a probability bound for the exact all-pairs event. -/
theorem integral_allPairsLowerDeficit_le {P : Measure Config} [IsProbabilityMeasure P]
    (μ : PlaneNorm) (n : ℕ) (b : ℝ) {C₀ t : ℝ} (hC : 0 ≤ C₀) (ht : 0 ≤ t) :
    (∫ ω, allPairsLowerDeficit μ ω n b C₀ ∂P) ≤ t + 2 * muMax μ +
      (muMax μ * C₀ * n) *
        (P {ω | ∃ xy : MetricGraphPairs n b C₀,
          (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
            μ.1 (xy.val.2.val - xy.val.1.val) - t - 2 * muMax μ}).toReal := by
  have hM := muMax_nonneg μ
  let : Nonempty (MetricGraphPairs n b C₀) := nonempty_pairs n b hC
  have heq : {ω | t + 2 * muMax μ < allPairsLowerDeficit μ ω n b C₀} =
      {ω | ∃ xy : MetricGraphPairs n b C₀,
        (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
          μ.1 (xy.val.2.val - xy.val.1.val) - t - 2 * muMax μ} := by
    ext ω
    have ha : 0 ≤ t + 2 * muMax μ := by positivity
    constructor
    · intro h
      change t + 2 * muMax μ < allPairsLowerDeficit μ ω n b C₀ at h
      unfold allPairsLowerDeficit at h
      obtain ⟨xy, hxy⟩ := exists_lt_of_lt_ciSup h
      have hlt := (lt_max_iff.1 hxy).resolve_right (not_lt_of_ge ha)
      exact ⟨xy, by linarith only [hlt]⟩
    · rintro ⟨xy, hxy⟩
      apply lt_of_lt_of_le ?_ (le_ciSup (MetricGraph.bddAbove_pairDeficits μ ω n b C₀) xy)
      exact (by linarith only [hxy] : t + 2 * muMax μ <
        μ.1 (xy.val.2.val - xy.val.1.val) - (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ)).trans_le
          (le_max_left _ _)
  have h := integral_le_threshold_add_prob (P := P)
    (MetricGraph.measurable_allPairsLowerDeficit μ n b C₀)
    (show 0 ≤ t + 2 * muMax μ by positivity)
    (fun ω => allPairsLowerDeficit_nonneg μ ω n b hC) (fun ω => allPairsLowerDeficit_le μ ω n b hC)
  rwa [heq] at h

end AhlbergHoffman.Strict.AllPairs
