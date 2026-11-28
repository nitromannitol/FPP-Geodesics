/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.SlotGeometry
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Attainment
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.NegativePart

/-! # A fixed integrable lower envelope for all slot-zero crossings

The bounds hold simultaneously for all fractional physical competitors.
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

def slotDefectEnvelope (I : Run P p S) (w : WorldKey) (j : ℤ) : I.Ω → ℝ :=
  wallDefectEnvelope hPF hp hMoment hμ I w j (-2) 1

theorem ae_slotDefectEnvelope_nonneg (I : Run P p S) (w : WorldKey) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ, 0 ≤ slotDefectEnvelope hPF hp hMoment hμ I w j ω := by
  filter_upwards [ae_wallPeriodDefect_nonneg hPF hp hMoment hμ I w] with ω hω
  intro j
  change 0 ≤ ∑ k ∈ Finset.Icc (-2 : ℤ) 1, wallPeriodDefect hPF hp hMoment hμ I w j k ω
  exact Finset.sum_nonneg (fun k _ => hω j k)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
