/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Threshold
public import AhlbergHoffman.Strict.R415.Integrator.Schedule

/-! # The metric event of the extraction and its threshold

`extractionMetricEventAt P F μ p e L n C₀` is the metric event of an extraction toward the
endpoint `e` of the flat: the metric event at the target `nearestVertex(nN e)` with the
exponent `χ_L = extractionChi (min p 2)`, the length factor of `MILength`, the box exponent
`L + 2` and a distance constant `C₀`. `eventually_extractionMetricEventAt`: from the
premises it fails with probability at most any `ε > 0` for all large `n`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open Integrator

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The metric event of an extraction run with distance constant
`C₀`: target `x_n^⋆` for the plan's length power, exponent `χ_L`, length factor of
`MILength`, box exponent `L + 2`. -/
def extractionMetricEventAt (P : Measure Config) (F : Measure ℝ≥0) (μ : PlaneNorm) (p : ℝ)
    (e : Plane) (L n : ℕ) (C₀ : ℝ) : Set Config :=
  MetricEvent μ (extractionTargetAt e L n) n (Geometry.extractionChi (min p 2))
    (lengthConstant P F μ (min p 2)) ((L : ℝ) + 2) C₀

/-- For large `n` the metric event toward an endpoint `e ≠ 0` fails with probability at
most `ε`. -/
theorem eventually_extractionMetricEventAt (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) {e : Plane} (he : e ≠ 0) (L : ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P (extractionMetricEventAt P F μ p e L n C₀)ᶜ ≤ ENNReal.ofReal ε := by
  have hp' : 1 < min p 2 := lt_min hp (by norm_num)
  obtain ⟨h0, h1, h2⟩ := Geometry.extractionChi_bounds hp'
  exact eventually_metric_probability_of_frozen hPF hp hMoment hAtom hμ he L h1 h2 h0
    (by have := Nat.cast_nonneg (α := ℝ) L; linarith) hC₀ hε

end AhlbergHoffman.Strict.R415.Recipes.Extraction
