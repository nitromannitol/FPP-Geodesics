/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Side
import Mathlib.Tactic

/-! # The weak-law metric events, uniformly in the threshold

For every face, request and orientation, the metric event toward the endpoint fails with
probability at most `1/(16 · links)` for all large `n` (`eventually_extractionMetricEventAt`;
the endpoint has norm one, and `1 ≤ C₀` is a conjunct of `sourceGeometry`, supplied by the numeric
hypothesis). The thresholds are chosen per face and request, before the threshold family, as
`UniformBounds` requires.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure F] in
/-- `1 ≤ C₀` is a conjunct of `sourceGeometry`. -/
theorem one_le_C₀_of_sourceGeometry {f : FlatFace μ} (b : Plan f) (o : Fin 2) (θ : Access.ThinShape)
    (ch : Extraction.ExtractionChoices)
    (h : Closure.sourceGeometry (P := P) (F := F) (p := p) b o θ ch) : 1 ≤ ch.C₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The endpoints of a face are nonzero. -/
theorem orientEnd_ne_zero (f : FlatFace μ) (o : Fin 2) : Extraction.orientEnd f o ≠ 0 := by
  intro h
  have hn := Extraction.norm_orientEnd f o
  rw [h, map_zero] at hn
  exact zero_ne_one hn

/-- **The weak-law metric events toward both endpoints** fail with probability at
most `1/(16 · links)` above a threshold chosen per face and request. -/
theorem metric_uniform_of (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (hnumeric : Closure.OrderedNumeric hPF hp hMoment hμ (Closure.orderedData hPF hp hMoment hμ)) :
    UniformBounds fun (x : ThresholdFamily (Closure.orderedData hPF hp hMoment hμ).schedule.constants)
      (I : Run P p (withThreshold (Closure.orderedData hPF hp hMoment hμ).schedule.constants
        (Closure.orderedData hPF hp hMoment hμ).schedule.plan x)) =>
      ∀ o : Fin 2, P (Closure.metricAt hPF hp hMoment hμ I o)ᶜ ≤
        ENNReal.ofReal (1 / (16 * ((I.plan.links : ℕ) : ℝ))) := by
  have hC₀ : ∀ f r o, 1 ≤ ((Closure.orderedData hPF hp hMoment hμ).fine f r o).C₀ := fun f r o =>
    one_le_C₀_of_sourceGeometry _ o _ _ (hnumeric.2.2.2.2.2.2.2.2.2.2.2.1 f r o)
  have hev : ∀ f r (o : Fin 2), ∀ᶠ n : ℕ in atTop,
      P (Extraction.extractionMetricEventAt P F μ p (Extraction.orientEnd f o)
        ((Closure.orderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower n
        ((Closure.orderedData hPF hp hMoment hμ).fine f r o).C₀)ᶜ ≤
      ENNReal.ofReal (1 / (16 * ((((Closure.orderedData hPF hp hMoment hμ).schedule.plan f r).links :
        ℕ) : ℝ))) := by
    intro f r o
    have hl : (0 : ℝ) < ((((Closure.orderedData hPF hp hMoment hμ).schedule.plan f r).links :
        ℕ) : ℝ) := by exact_mod_cast PNat.pos _
    exact Extraction.eventually_extractionMetricEventAt hPF hp hMoment hAtom hμ
      (orientEnd_ne_zero f o) _ (hC₀ f r o) (by positivity)
  choose N hN using fun f r o => eventually_atTop.mp (hev f r o)
  refine ⟨fun f r _ _ _ _ => (1, ⟨max (N f r 0) (N f r 1) + 1, Nat.succ_pos _⟩), ?_⟩
  intro t I _ hlarge o
  have hn : max (N I.f I.request 0) (N I.f I.request 1) + 1 ≤ (I.n : ℕ) :=
    (PNat.coe_le_coe _ _).mpr hlarge
  have hmax := Nat.le_of_succ_le hn
  have h0 : N I.f I.request 0 ≤ (I.n : ℕ) := (le_max_left _ _).trans hmax
  have h1 : N I.f I.request 1 ≤ (I.n : ℕ) := (le_max_right _ _).trans hmax
  have hNo : N I.f I.request o ≤ (I.n : ℕ) := by
    fin_cases o
    · exact h0
    · exact h1
  exact hN I.f I.request o _ hNo

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors
