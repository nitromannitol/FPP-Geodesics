/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MapUpdateProdEq
public import AhlbergHoffman.Bigeo.Part1.UsableAux
public import Mathlib.Probability.ConditionalProbability

/-!
# Helpers for the compulsory-edge failure: resampling and thresholds

Source: Part I, Section 9 and (9.1).

* `ae_forall_ae_update_mem`: an almost sure property of the configuration holds, for almost every configuration
  and every edge, after replacing the weight of that edge by an independent draw of the weight law;
* `exists_thresholds`: for an atomless law `F` there are `l < h` with `F [0, l] > 0` and `F [0, h] < 1/64`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux

/-- Resampling one edge keeps an almost sure property: for almost every `ω`, for every edge `e`, almost every fresh
draw `s` of the weight law gives a configuration `update ω e s` still in `G` (when `G` has full measure). -/
theorem ae_forall_ae_update_mem {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {G : Set Config} (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    ∀ᵐ ω ∂P, ∀ e : Edge, ∀ᵐ s ∂F, Function.update ω e s ∈ G := by
  rw [ae_all_iff]
  intro e
  have hmap := map_update_prod_eq P F hPF e
  have hmeas : Measurable (fun p : Config × ℝ≥0 => Function.update p.1 e p.2) :=
    measurable_update'
  have h1 : ∀ᵐ p ∂(P.prod F), Function.update p.1 e p.2 ∈ G :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hmap]; exact hG)
  exact Measure.ae_ae_of_ae_prod h1

/-- Thresholds `l < h` for an atomless probability law: `F [0, l] > 0` and `F [0, h] < 1/64`. -/
theorem exists_thresholds (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ∀ x : ℝ≥0, F {x} = 0) :
    ∃ l h : ℝ≥0, l < h ∧ 0 < F (Iic l) ∧ F (Iic h) < 1 / 64 := by
  obtain ⟨a₀, b₀, hab, hpos, hlt⟩ := Bigeo.Part1.exists_isUsableThresholds_of_atomless F hF
  obtain ⟨h, h1, h2⟩ := exists_between hab
  exact ⟨a₀, h, h1, hpos, lt_of_le_of_lt (measure_mono (Iic_subset_Iio.2 h2)) hlt⟩

end AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux
