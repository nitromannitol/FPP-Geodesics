/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RouteEvent
public import AhlbergHoffman.Strict.Roads.EventProbabilities

/-! # Original-law event bounds for an actual admissible road pair

The comparison-route event
costs at most 404 beta / saving, and failure of the old total-defect bound
costs at most 808 beta / saving. Beta is the maximum of the two
period-zero means, not an added hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+} {U : PrivateField}
variable {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
variable (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
variable (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)

def rectangleMean : ℝ :=
  letI := U.sampleMeasurable
  max (∫ q, signedPeriod f.h RA q 0 ∂(P.prod (Measure.infinitePi U.law)))
    (∫ q, signedPeriod f.h RB q 0 ∂(P.prod (Measure.infinitePi U.law)))

theorem ae_sidePeriodDefect_nonneg {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    {d : Plane} {r : ℝ} (R : AdmissibleRoad P n g.frame d r U) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), 0 ≤ sidePeriodDefect B R q := by
  let := U.sampleMeasurable
  filter_upwards [ae_periodDefect_nonneg hB R] with q hq
  exact Finset.sum_nonneg (fun k _ => hq k)

theorem ae_firstDefectBound_nonneg {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P f.h B) (za : ℤ × ℤ) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), 0 ≤ firstDefectBound g RA RB B za q := by
  let := U.sampleMeasurable
  filter_upwards [ae_sidePeriodDefect_nonneg g hB RA,
    (measurePreserving_inputShift hPF U ((200 : ℤ) • za)).quasiMeasurePreserving.ae
      (ae_sidePeriodDefect_nonneg g hB RB)] with q hq hq'
  exact add_nonneg hq hq'

theorem ae_secondDefectBound_nonneg {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P f.h B) (zb : ℤ × ℤ) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), 0 ≤ secondDefectBound g RA RB B zb q := by
  let := U.sampleMeasurable
  filter_upwards [ae_sidePeriodDefect_nonneg g hB RB,
    (measurePreserving_inputShift hPF U ((200 : ℤ) • zb)).quasiMeasurePreserving.ae
      (ae_sidePeriodDefect_nonneg g hB RA)] with q hq hq'
  exact add_nonneg hq hq'

theorem measureReal_rectangleSavingEvent_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P f.h B) (za zb : ℤ × ℤ)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ (g.s : ℝ)/1000)
    {saving : ℝ} (hsaving : 0 < saving) :
    letI := U.sampleMeasurable
    (P.prod (Measure.infinitePi U.law)).real (routeSavingEvent (rectangleSecond g RA RB za zb) saving) ≤
      404 * rectangleMean g RA RB / saving := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hbound := measureReal_routeSavingEvent_le_integral_div (Measure.infinitePi U.law) hB
    (rectangleSecond g RA RB za zb) (integrable_secondDefectBound g RA RB hPF hB zb)
    (ae_secondDefectBound_nonneg g RA RB hPF hB zb) (by
      filter_upwards [ae_rectangle_defect_bounds g RA RB hPF hB za zb hscale] with q hq
      exact fun p hp => (hq.2 p hp).2) hsaving
  apply hbound.trans
  apply div_le_div_of_nonneg_right ?_ hsaving.le
  rw [integral_secondDefectBound g RA RB hPF hB zb]
  have ha := le_max_left (∫ q, signedPeriod f.h RA q 0 ∂(P.prod (Measure.infinitePi U.law)))
    (∫ q, signedPeriod f.h RB q 0 ∂(P.prod (Measure.infinitePi U.law)))
  have hb := le_max_right (∫ q, signedPeriod f.h RA q 0 ∂(P.prod (Measure.infinitePi U.law)))
    (∫ q, signedPeriod f.h RB q 0 ∂(P.prod (Measure.infinitePi U.law)))
  change _ ≤ 404 * max _ _
  linarith only [ha, hb]

theorem measureReal_large_totalDefect_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P f.h B) (za zb : ℤ × ℤ)
    {saving : ℝ} (hsaving : 0 < saving) :
    letI := U.sampleMeasurable
    (P.prod (Measure.infinitePi U.law)).real
      {q | saving < firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q} ≤
        808 * rectangleMean g RA RB / saving := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hi := (integrable_firstDefectBound g RA RB hPF hB za).add
    (integrable_secondDefectBound g RA RB hPF hB zb)
  have h0 : ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      0 ≤ firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q := by
    filter_upwards [ae_firstDefectBound_nonneg g RA RB hPF hB za,
      ae_secondDefectBound_nonneg g RA RB hPF hB zb] with q hq hq'
    exact add_nonneg hq hq'
  have hsubset : {q | saving < firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q} ⊆
      {q | saving ≤ firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q} := by
    intro q hq
    change saving < firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q at hq
    change saving ≤ firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q
    exact hq.le
  apply (measureReal_mono hsubset (measure_ne_top _ _)).trans
  apply (le_div_iff₀ hsaving).mpr
  have hh := mul_meas_ge_le_integral_of_nonneg h0 hi saving
  rw [integral_add (integrable_firstDefectBound g RA RB hPF hB za)
    (integrable_secondDefectBound g RA RB hPF hB zb),
    integral_firstDefectBound g RA RB hPF hB za, integral_secondDefectBound g RA RB hPF hB zb] at hh
  have ha := le_max_left (∫ q, signedPeriod f.h RA q 0 ∂(P.prod (Measure.infinitePi U.law)))
    (∫ q, signedPeriod f.h RB q 0 ∂(P.prod (Measure.infinitePi U.law)))
  have hb := le_max_right (∫ q, signedPeriod f.h RA q 0 ∂(P.prod (Measure.infinitePi U.law)))
    (∫ q, signedPeriod f.h RB q 0 ∂(P.prod (Measure.infinitePi U.law)))
  change _ ≤ 808 * max _ _
  linarith only [hh, ha, hb]

end AhlbergHoffman.Strict.Roads
