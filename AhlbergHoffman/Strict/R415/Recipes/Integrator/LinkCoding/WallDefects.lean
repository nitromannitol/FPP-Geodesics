/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Averaging
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WindowCosts
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Integrable defect envelopes for the actual phased walls

The envelopes are
predetermined blocks of marked periods; selected occurrences may use
the entire world.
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

theorem integrable_wall_cutPotential (I : Run P p S) (w : WorldKey) (j k : ℤ) :
    Integrable (fun ω => occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I w ω) (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k))
      (I.Q F) := by
  have hR : Measurable (Links.wall I w j) :=
    Recipes.Integrator.measurable_road I w (Gauges.wallCopy I w j)
  have hu := Primary.measurable_cutParameter_int hR (measurable_const (a := k))
  have hf := integrable_wall_form_of_clock_bound hPF I w j I.f.h _ hu k.natAbs
    (fun ω => by rw [P1.clock_cutParameter]; simpa only [Nat.cast_natAbs, Int.cast_abs] using (le_refl |(k : ℝ)|))
  have hpot := Recipes.Integrator.integrable_potential hPF hp hMoment hμ I
    (w, Gauges.wallCopy I w j, k, 0)
  have heq : Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0) =
      fun ω => occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k) -
        I.f.h (walkPoint (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k)) := by
    funext ω
    simp only [Gauges.potential, Gauges.anchor, Gauges.anchorParameter_zero,
      graphPotential_walkPointGraph, labelWorld, Links.wall]
    rfl
  rw [heq] at hpot
  apply (hpot.add hf).congr
  filter_upwards [] with ω
  simp only [Pi.add_apply]
  ring

theorem integrable_wallPeriodDefect (I : Run P p S) (w : WorldKey) (j k : ℤ) :
    Integrable (wallPeriodDefect hPF hp hMoment hμ I w j k) (I.Q F) := by
  have hpot := (integrable_wall_cutPotential hPF hp hMoment hμ I w j (k + 1)).sub
    (integrable_wall_cutPotential hPF hp hMoment hμ I w j k)
  have hc := integrable_wall_periodCost hPF I w j k
  have heq : wallPeriodDefect hPF hp hMoment hμ I w j k = fun ω =>
      roadPeriodCost (Gauges.environment I w ω) (Links.wall I w j ω) k -
        (occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) (Links.wall I w j ω)
          (cutParameter (Links.wall I w j ω) (k + 1 : ℤ)) -
        occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) (Links.wall I w j ω)
          (cutParameter (Links.wall I w j ω) k)) := by
    funext ω
    simp only [wallPeriodDefect, intervalDefect, roadPeriodCost, fractionalOccurrenceCost,
      occurrenceOverlap, Int.cast_add, Int.cast_one]
  rw [heq]
  exact hc.sub hpot

def wallDefectEnvelope (I : Run P p S) (w : WorldKey) (j a b : ℤ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc a b, wallPeriodDefect hPF hp hMoment hμ I w j k ω

theorem integrable_wallDefectEnvelope (I : Run P p S) (w : WorldKey) (j a b : ℤ) :
    Integrable (wallDefectEnvelope hPF hp hMoment hμ I w j a b) (I.Q F) :=
  integrable_finsetSum _ fun k _ => integrable_wallPeriodDefect hPF hp hMoment hμ I w j k

theorem integral_wallDefectEnvelope_le (I : Run P p S) (w : WorldKey) (j a b : ℤ) :
    (∫ ω, wallDefectEnvelope hPF hp hMoment hμ I w j a b ω ∂I.Q F) ≤
      ((Finset.Icc a b).card : ℝ) * I.β := by
  unfold wallDefectEnvelope
  rw [integral_finsetSum _ (fun k _ => integrable_wallPeriodDefect hPF hp hMoment hμ I w j k)]
  calc
    _ ≤ ∑ _k ∈ Finset.Icc a b, I.β := Finset.sum_le_sum fun k _ =>
      integral_wallPeriodDefect_le hPF hp hMoment hμ I w j k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
