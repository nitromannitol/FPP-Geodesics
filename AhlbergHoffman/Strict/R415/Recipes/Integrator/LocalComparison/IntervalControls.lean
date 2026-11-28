/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.ComparisonEnvelopes

/-! # Simultaneous controls for the three comparison intervals

These pointwise predicates are
proved from the actual calibration; none is a side condition.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

def IntervalControl (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (e : Config) (R : ParametrizedWalk) (k : ℤ) (E : ℝ) : Prop :=
  ∀ u v : ℝ, R.1.2 u ∈ Icc ((k : ℝ)-8) (k+8) → R.1.2 v ∈ Icc ((k : ℝ)-8) (k+8) →
    |signedCost h e R u v - centeredValue h B e R v + centeredValue h B e R u| ≤ E

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem ae_label_control (I : Run P p S) (l : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) ω) (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω)
      l.2.2.1 (labelEnvelope hPF hp hMoment hμ I l b ω) := by
  filter_upwards [ae_phaseInterval_error_le hPF hp hMoment hμ I (labelWorld l) l.2.1 b
    (i := l.2.2.1-8) (j := l.2.2.1+8) (by omega)] with ω hω
  intro u v hu hv
  exact hω u v (by simpa only [Int.cast_sub, Int.cast_add, Int.cast_ofNat] using hu)
    (by simpa only [Int.cast_sub, Int.cast_add, Int.cast_ofNat] using hv)

theorem ae_aux_control (I : Run P p S) (l : I.Λ) :
    ∀ᵐ ω ∂I.Q F, IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) ω) (auxRoad I l ω) 0
      (auxEnvelope hPF hp hMoment hμ I l ω) := by
  filter_upwards [ae_auxInterval_error hPF hp hMoment hμ I l] with ω hω
  intro u v hu hv
  exact hω u v (by simpa only [Int.cast_zero, zero_sub, zero_add] using hu)
    (by simpa only [Int.cast_zero, zero_sub, zero_add] using hv)

theorem phaseAnchor_window {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : PlaneNorm} {S : Schedule μ} (I : Run P p S) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω).1.2 (phaseAnchorParameter I l b ω) ∈
      Icc ((l.2.2.1 : ℝ)-8) (l.2.2.1+8) := by
  have h := phaseAnchor_clock_bounds I l b ω
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
