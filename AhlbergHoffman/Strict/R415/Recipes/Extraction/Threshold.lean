/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Metric
public import AhlbergHoffman.Strict.R415.Geometry.Targets
public import AhlbergHoffman.Strict.MI.Assembly
import AhlbergHoffman.Strict.Providers.StageA.MomentMonotone

/-! # The metric-event threshold at the extraction target

The target `x_n^⋆` is a deterministic nearest vertex of `𝒢_n` to `Na`.

* `extractionTargetAt e` is the microscopic target `nearestVertex(nN e)` toward an
  endpoint `e` of the flat, for the length power `L`, `N = n^L`; its `ℓ¹` length tends to
  infinity.
* `eventually_metric_probability`: for the law's metric inputs, the metric event
  at this target fails with probability at most any `ε > 0` for all large `n`.
* `eventually_metric_probability_of_frozen`: the same from the premises
  (iid weights, `1 < p`, finite `p`-moment, atom bound, shape norm), through
  `MI.mi_holds` at the exponent `min p 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The microscopic extraction target toward an endpoint `e` of the flat:
`nearestVertex(nN e)`, `N = n^L`, applied per template. -/
def extractionTargetAt (e : Plane) (L n : ℕ) : ℤ × ℤ :=
  Geometry.nearestVertex (((n * n ^ L : ℕ) : ℝ) • e)

theorem tendsto_latticeL1_extractionTargetAt {e : Plane} (he : e ≠ 0) (L : ℕ) :
    Tendsto (fun n => latticeL1 (extractionTargetAt e L n)) atTop atTop := by
  have hS : Tendsto (fun n : ℕ => (((n * n ^ L : ℕ) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono (fun n => ?_) tendsto_id
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right n (Nat.pow_pos h)
  exact Geometry.nearestVertex_length_tendsto he hS (fun n => Nat.cast_nonneg _)

/-- **The metric event at the target fails with probability at most `ε`**, for all
large `n` and every `ε > 0`. -/
theorem eventually_metric_probability {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {μ : PlaneNorm} {p : ℝ} (hp : 1 < p)
    (hSP : MISinglePair P μ p) (hAP : MIAllPairsLower P μ p) (hL : MILength P F μ p)
    {e : Plane} (he : e ≠ 0) (L : ℕ) {α b C₀ : ℝ} (hα : chi p < α) (hα1 : α < 1) (hα0 : 0 < α)
    (hb : 1 ≤ b) (hC₀ : 1 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P (MetricEvent μ (extractionTargetAt e L n) n α
      (lengthConstant P F μ p) b C₀)ᶜ ≤ ENNReal.ofReal ε :=
  metricEvent_compl_eventually_le hp hSP hAP hL hα hα1 hα0 hb hC₀ (extractionTargetAt e L)
    (tendsto_latticeL1_extractionTargetAt he L) hε

/-- The same from the premises, at the exponent `p' = min p 2` of the metric
inputs (their range is `1 < p ≤ 2`). -/
theorem eventually_metric_probability_of_frozen {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {p : ℝ} (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {e : Plane} (he : e ≠ 0) (L : ℕ) {α b C₀ : ℝ}
    (hα : chi (min p 2) < α) (hα1 : α < 1) (hα0 : 0 < α) (hb : 1 ≤ b) (hC₀ : 1 ≤ C₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P (MetricEvent μ (extractionTargetAt e L n) n α
      (lengthConstant P F μ (min p 2)) b C₀)ᶜ ≤ ENNReal.ofReal ε := by
  have hp' : 1 < min p 2 := lt_min hp (by norm_num)
  have hMoment' : ∫⁻ t, (t : ℝ≥0∞) ^ min p 2 ∂F < ∞ :=
    Providers.StageA.lintegral_rpow_lt_top_of_le F (zero_lt_one.trans hp').le (min_le_left p 2)
      hMoment
  obtain ⟨hSP, hAP, _, hL, _⟩ := MI.mi_holds hPF hp' (min_le_right p 2) hMoment' hAtom hμ
  exact eventually_metric_probability hp' hSP hAP hL he L hα hα1 hα0 hb hC₀ hε

end AhlbergHoffman.Strict.R415.Recipes.Extraction
