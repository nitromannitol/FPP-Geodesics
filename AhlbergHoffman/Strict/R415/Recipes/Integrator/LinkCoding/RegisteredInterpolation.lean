/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.AnchorEnvelope
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CorrectedPeriods

/-! # Interpolated registered gauges differ from calibration by bounded defects

The exact identity works
for arbitrary marked gauges, including every registration parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem abs_interpolation_error_le {E E' E₀ A D d d' θ : ℝ}
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hA : |E-E₀| ≤ A) (hA' : |E'-E₀| ≤ A)
    (hd : |d| ≤ D) (hd' : |d'| ≤ D) :
    |(1-θ)*E + θ*E' + d - θ*d' - E₀| ≤ A+2*D := by
  have ht := mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hA)
  have ht' := mul_nonneg hθ.1 (sub_nonneg.mpr hA')
  have hD : 0 ≤ D := (abs_nonneg d').trans hd'
  have hmul : |θ*d'| ≤ D := by
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact (mul_le_mul_of_nonneg_left hd' hθ.1).trans
      (by nlinarith only [hθ.2,hD])
  calc
    _ = |((1-θ)*(E-E₀)+θ*(E'-E₀)) + (d-θ*d')| := by congr 1; ring
    _ ≤ |(1-θ)*(E-E₀)+θ*(E'-E₀)| + |d-θ*d'| := abs_add_le _ _
    _ ≤ (|(1-θ)*(E-E₀)|+|θ*(E'-E₀)|) + (|d|+|θ*d'|) :=
      add_le_add (abs_add_le _ _) (abs_sub _ _)
    _ ≤ A+2*D := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2),abs_of_nonneg hθ.1]
      linarith only [ht,ht',hd,hmul]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
