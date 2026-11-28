/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CenterGauges
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
public import AhlbergHoffman.Strict.R415.Integrator.RecipeData

/-! # Integrable negative parts of the actual fractional links

The admitted
roads' finite physical period means give qualitative integrability of the
samplewise lower bound from LinkBounds. This proves integrability of the
negative part, including empty crossing classes. It does not give the
uniform Cβ estimate; that requires the calibration/gauge envelope bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

open AhlbergHoffman.Strict.R415.Integrator

theorem integrable_lowerCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Integrable (Links.lowerCost hPF hp hMoment hμ I w j row) (I.Q F) := by
  obtain ⟨ML, hML⟩ := exists_center_window_clock_bound I w j row
  obtain ⟨MR, hMR⟩ := exists_center_window_clock_bound I w (j + 1) row
  have hL := integrable_wall_rawCost_of_clock_bounds hPF I w j I.f.h
    (Links.center I w j row) (Links.lowerOccurrence I w j row)
    (measurable_center I w j row) (measurable_lowerOccurrence I w j row) ML
    (fun ω => (hML ω).1) (fun ω => (hML ω).2.1)
  have hR := integrable_wall_rawCost_of_clock_bounds hPF I w (j + 1) I.f.h
    (Links.upperOccurrence I w (j + 1) row) (Links.center I w (j + 1) row)
    (measurable_upperOccurrence I w (j + 1) row) (measurable_center I w (j + 1) row) MR
    (fun ω => (hMR ω).2.2) (fun ω => (hMR ω).1)
  have hposL := integrable_wall_form_of_clock_bound hPF I w j I.f.h
    (Links.lowerOccurrence I w j row) (measurable_lowerOccurrence I w j row) ML (fun ω => (hML ω).2.1)
  have hposR := integrable_wall_form_of_clock_bound hPF I w (j + 1) I.f.h
    (Links.upperOccurrence I w (j + 1) row) (measurable_upperOccurrence I w (j + 1) row) MR (fun ω => (hMR ω).2.2)
  have hi := (((hL.add hR).sub (hposR.sub hposL)).add
    (integrable_centerGauge hPF hp hMoment hμ I w j row)).sub
      (integrable_centerGauge hPF hp hMoment hμ I w (j + 1) row)
  apply hi.congr
  filter_upwards [] with ω
  simp only [Links.lowerCost, map_sub, Pi.add_apply, Pi.sub_apply]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
