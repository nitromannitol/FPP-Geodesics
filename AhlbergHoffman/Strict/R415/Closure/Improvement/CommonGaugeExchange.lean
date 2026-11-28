/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CommonGauge
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonExchange

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Improvement
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

omit hPF hp hMoment hμ in
/-- Comparison-to-comparison exchange. The displayed coordinate swap fixes the
common inputs (including the entire generating private completion and its
seeds), and preserves the reused anchor at EVERY sample. It never
exchanges a comparison world with the generating completion. -/
theorem commonCompletion_exchange
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ) :
    ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o b : Fin 2) (w : WorldKey),
      (w = comparisonWorld o b ∨ ∃ side i, w = transitionKey I o side i) →
      MeasurePreserving (comparisonSwap I (comparisonWorld o b) w) (I.Q F) (I.Q F) ∧
      ∀ ω : I.Ω,
        (∀ q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b),
          comparisonSwap I (comparisonWorld o b) w ω q = ω q) ∧
        Gauges.environment I w (comparisonSwap I (comparisonWorld o b) w ω) =
          Gauges.environment I (comparisonWorld o b) ω ∧
        ∀ k : ℤ,
          Gauges.anchor I (w, preservedCopy I o b, k, 0)
              (comparisonSwap I (comparisonWorld o b) w ω) =
            Gauges.anchor I (comparisonWorld o b, preservedCopy I o b, k, 0) ω := by
  intro S I hI o b w hw
  exact Proofs.PilotCommon.commonCompletion_exchange_of I hI o b w hw

/-- The equal-mean consequence of the exchange: a change of variables followed by a.e. equality,
with the SAME edge-measurable calibration in both worlds. -/
theorem commonPotential_mean (S : Schedule μ) (I : Run P p S) (hI : Side I)
    (o b : Fin 2) (w : WorldKey)
    (hw : w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
      ∃ side i, w = transitionKey I o side i) (k : ℤ) :
    (∫ ω, Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, k, 0) ω ∂I.Q F) =
    ∫ ω, Gauges.potential hPF hp hMoment hμ I
      (comparisonWorld o b, preservedCopy I o b, k, 0) ω ∂I.Q F := by
  let T := comparisonSwap I (comparisonWorld o b) w
  have hw' : w = comparisonWorld o b ∨ ∃ side i, w = transitionKey I o side i := hw
  obtain ⟨hT, h⟩ := commonCompletion_exchange hPF hp hMoment hμ S I hI o b w hw'
  have hm := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
    (w, preservedCopy I o b, k, 0)
  have heq : (fun ω => Gauges.potential hPF hp hMoment hμ I
      (w, preservedCopy I o b, k, 0) (T ω)) =ᵐ[I.Q F]
      (fun ω => Gauges.potential hPF hp hMoment hμ I
        (comparisonWorld o b, preservedCopy I o b, k, 0) ω) := by
    filter_upwards [] with ω
    have hω := h ω
    simp only [Gauges.potential, labelWorld, T, hω.2.1, hω.2.2 k]
  calc
    _ = ∫ ω, Gauges.potential hPF hp hMoment hμ I
        (w, preservedCopy I o b, k, 0) ω ∂(I.Q F).map T := by rw [hT.map_eq]
    _ = ∫ ω, Gauges.potential hPF hp hMoment hμ I
        (w, preservedCopy I o b, k, 0) (T ω) ∂I.Q F :=
      integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := integral_congr_ae heq

end AhlbergHoffman.Strict.R415.Closure.Improvement
