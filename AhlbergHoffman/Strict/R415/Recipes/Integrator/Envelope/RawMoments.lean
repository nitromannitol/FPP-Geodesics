/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.RawWindows
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Raw window means with thresholds chosen before the scale and roads

The threshold uses only the plan, the window
length, and the fixed MI exponent. No selected interval is an input.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure P] in
/-- This choice is made from a plan, before n or either road is supplied. -/
theorem exists_metric_mean_threshold (hMI : MIAllPairsLower P μ p) {f : FlatFace μ}
    (b : Plan f) (M : ℕ) {α : ℝ} (hα : chi p < α) (hα1 : α < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Integrable (fun env => allPairsLowerDeficit μ env n 2 (4*planRadius b M+1)) P ∧
        ∫ env, allPairsLowerDeficit μ env n 2 (4*planRadius b M+1) ∂P ≤ 2*(n : ℝ)^α+2*muMax μ := by
  have hB : 0 ≤ planRadius b M := by
    have hs : 0 ≤ (b.g.s : ℝ)/1000 := by have := b.g.s_pos; positivity
    unfold planRadius
    positivity
  obtain ⟨C,c,-,-,N,-,hn⟩ := hMI 2 (4*planRadius b M+1) α (by norm_num) (by linarith) hα hα1
  exact ⟨N,fun n hn' => (hn n hn').2⟩

def metricThreshold (hMI : MIAllPairsLower P μ p) {f : FlatFace μ} (b : Plan f) (M : ℕ)
    {α : ℝ} (hα : chi p < α) (hα1 : α < 1) : ℕ :=
  Classical.choose (exists_metric_mean_threshold hMI b M hα hα1)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
