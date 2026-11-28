/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallDefects

/-! # Calibrated lower bounds for every fractional physical crossing

Domination
applies to the metric-graph path. The remaining terms are signed
wall defects and differences between gauges and centered calibration.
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

def wallPotential (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u : ℝ) : ℝ :=
  occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
    (Gauges.environment I w ω) (Links.wall I w j ω) u - I.f.h (walkPoint (Links.wall I w j ω) u)

def wallSignedDefect (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u v : ℝ) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w j ω) u v -
    wallPotential hPF hp hMoment hμ I w j ω v + wallPotential hPF hp hMoment hμ I w j ω u

theorem wallSignedDefect_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u v : ℝ) :
    wallSignedDefect hPF hp hMoment hμ I w j ω u v =
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) v -
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) u := by
  simp only [wallSignedDefect, wallPotential, P2.rawOccurrenceCost, P2.signedOccurrencePrimitive,
    defectPrimitive, interpolateSequence_sub_sequence, occurrencePotential]
  ring

theorem wallDefectEnvelope_eq (I : Run P p S) (w : WorldKey) (j : ℤ)
    {a b : ℤ} (hab : a ≤ b) (ω : I.Ω) :
    wallDefectEnvelope hPF hp hMoment hμ I w j a b ω =
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) (b + 1 : ℤ)) -
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) a) := by
  have he (k : ℤ) : wallPeriodDefect hPF hp hMoment hμ I w j k ω =
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) (k + 1 : ℤ)) -
      defectPrimitive (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
        (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k) := by
    unfold wallPeriodDefect
    rw [intervalDefect_eq_primitive _ _ _ (monotone_cutParameter _ (by linarith))]
    simp only [Int.cast_add, Int.cast_one]
  simp only [wallDefectEnvelope, he]
  exact sum_Icc_telescope (fun k : ℤ => defectPrimitive
    (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
      (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k)) hab

theorem ae_wallSignedDefect_bound (I : Run P p S) (w : WorldKey) (j : ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    ∀ᵐ ω ∂I.Q F, ∀ u v : ℝ,
      cutParameter (Links.wall I w j ω) a ≤ u →
      u ≤ cutParameter (Links.wall I w j ω) (b + 1 : ℤ) →
      cutParameter (Links.wall I w j ω) a ≤ v →
      v ≤ cutParameter (Links.wall I w j ω) (b + 1 : ℤ) →
      |wallSignedDefect hPF hp hMoment hμ I w j ω u v| ≤
        wallDefectEnvelope hPF hp hMoment hμ I w j a b ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  intro u v hu hu' hv hv'
  have hmono := monotone_defectPrimitive (B := Gauges.calibration hPF hp hMoment hμ I.f)
    (ω := Gauges.environment I w ω) (p := Links.wall I w j ω)
    (fun k => (le_abs_self _).trans (hω _ _ ((Links.wall I w j ω).2.1 k)))
  rw [wallSignedDefect_eq, wallDefectEnvelope_eq hPF hp hMoment hμ I w j hab]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hmono hv') (hmono hu),
    sub_le_sub (hmono hu') (hmono hv)⟩

theorem ae_cost_lower_calibrated (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    ∀ᵐ ω ∂I.Q F, ∀ c : Links.Crossing I w j row ω,
      wallPotential hPF hp hMoment hμ I w (j + 1) ω (Links.center I w (j + 1) row ω) -
      wallPotential hPF hp hMoment hμ I w j ω (Links.center I w j row ω) +
      Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
      Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (Links.center I w (j + 1) row ω) -
      |wallSignedDefect hPF hp hMoment hμ I w j ω (Links.center I w j row ω) c.leftOccurrence| -
      |wallSignedDefect hPF hp hMoment hμ I w (j + 1) ω c.rightOccurrence
        (Links.center I w (j + 1) row ω)| ≤ Links.cost hPF hp hMoment hμ I w j row ω c := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_pathDefect_nonneg] with ω hω
  intro c
  have hc := hω _ _ c.path
  simp only [Calibration.pathDefect, Calibration.graphIncrement, graphPotential_walkPointGraph] at hc
  have hl := neg_abs_le (wallSignedDefect hPF hp hMoment hμ I w j ω
    (Links.center I w j row ω) c.leftOccurrence)
  have hr := neg_abs_le (wallSignedDefect hPF hp hMoment hμ I w (j + 1) ω
    c.rightOccurrence (Links.center I w (j + 1) row ω))
  simp only [wallSignedDefect, wallPotential] at hl hr ⊢
  simp only [Links.cost, map_sub]
  linarith only [hc, hl, hr]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
