/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CalibratedCrossings

/-! # Corrected periods equal defects minus gauge-error increments

The identity concerns the actual
marked gauges. The quantitative conclusion keeps its increment estimate
as an explicit hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem marked_potential_eq_wallPotential (I : Run P p S) (w : WorldKey) (j k : ℤ) :
    Gauges.potential hPF hp hMoment hμ I (markedLabel I w (j, k)) =
      fun ω => wallPotential hPF hp hMoment hμ I w j ω (cutParameter (Links.wall I w j ω) k) := by
  funext ω
  simp only [markedLabel, Gauges.potential, Gauges.anchor, Gauges.anchorParameter_zero,
    graphPotential_walkPointGraph, wallPotential, Links.wall, labelWorld]
  rfl

theorem ae_wallPeriodDefect_nonneg (I : Run P p S) (w : WorldKey) :
    ∀ᵐ ω ∂I.Q F, ∀ j k : ℤ, 0 ≤ wallPeriodDefect hPF hp hMoment hμ I w j k ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (ae_all_intervalDefect_nonneg (Gauges.calibration_spec hPF hp hMoment hμ I.f))] with ω hω
  intro j k
  exact hω _ _ _ (monotone_cutParameter _ (by linarith))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
