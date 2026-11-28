/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RectangleRules

/-! # Expected defect bounds for the two actual rectangle routes

Each finite route's
defect is bounded by two sums of 202 actual period defects. Their integrals
are computed in the unchanged complete original product law.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+} {U : PrivateField}
variable {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
variable (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
variable (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)

def firstDefectBound (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (za : ℤ × ℤ)
    (q : Config × (U.Index → U.Sample)) : ℝ :=
  sidePeriodDefect B RA q + sidePeriodDefect B RB (inputShift U ((200 : ℤ) • za) q)

def secondDefectBound (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (zb : ℤ × ℤ)
    (q : Config × (U.Index → U.Sample)) : ℝ :=
  sidePeriodDefect B RB q + sidePeriodDefect B RA (inputShift U ((200 : ℤ) • zb) q)

theorem integrable_firstDefectBound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) (za : ℤ × ℤ) :
    letI := U.sampleMeasurable
    Integrable (firstDefectBound g RA RB B za) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact (integrable_sidePeriodDefect hB RA).add
    ((measurePreserving_inputShift hPF U _).integrable_comp_of_integrable
      (integrable_sidePeriodDefect hB RB))

theorem integrable_secondDefectBound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) (zb : ℤ × ℤ) :
    letI := U.sampleMeasurable
    Integrable (secondDefectBound g RA RB B zb) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact (integrable_sidePeriodDefect hB RB).add
    ((measurePreserving_inputShift hPF U _).integrable_comp_of_integrable
      (integrable_sidePeriodDefect hB RA))

theorem integral_firstDefectBound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) (za : ℤ × ℤ) :
    letI := U.sampleMeasurable
    (∫ q, firstDefectBound g RA RB B za q ∂(P.prod (Measure.infinitePi U.law))) =
      202 * ((∫ q, signedPeriod h RA q 0 ∂(P.prod (Measure.infinitePi U.law))) +
        ∫ q, signedPeriod h RB q 0 ∂(P.prod (Measure.infinitePi U.law))) := by
  let := U.sampleMeasurable
  unfold firstDefectBound
  have hi : Integrable (fun q => sidePeriodDefect B RB (inputShift U ((200 : ℤ) • za) q))
      (P.prod (Measure.infinitePi U.law)) :=
    (measurePreserving_inputShift hPF U ((200 : ℤ) • za)).integrable_comp_of_integrable
      (integrable_sidePeriodDefect hB RB)
  rw [integral_add (integrable_sidePeriodDefect hB RA)
    hi,
    integral_comp_eq (measurePreserving_inputShift hPF U ((200 : ℤ) • za)) (integrable_sidePeriodDefect hB RB).aestronglyMeasurable,
    integral_sidePeriodDefect hPF hB RA, integral_sidePeriodDefect hPF hB RB, mul_add]

theorem integral_secondDefectBound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B) (zb : ℤ × ℤ) :
    letI := U.sampleMeasurable
    (∫ q, secondDefectBound g RA RB B zb q ∂(P.prod (Measure.infinitePi U.law))) =
      202 * ((∫ q, signedPeriod h RA q 0 ∂(P.prod (Measure.infinitePi U.law))) +
        ∫ q, signedPeriod h RB q 0 ∂(P.prod (Measure.infinitePi U.law))) := by
  let := U.sampleMeasurable
  unfold secondDefectBound
  have hi : Integrable (fun q => sidePeriodDefect B RA (inputShift U ((200 : ℤ) • zb) q))
      (P.prod (Measure.infinitePi U.law)) :=
    (measurePreserving_inputShift hPF U ((200 : ℤ) • zb)).integrable_comp_of_integrable
      (integrable_sidePeriodDefect hB RA)
  rw [integral_add (integrable_sidePeriodDefect hB RB)
    hi,
    integral_comp_eq (measurePreserving_inputShift hPF U ((200 : ℤ) • zb)) (integrable_sidePeriodDefect hB RA).aestronglyMeasurable,
    integral_sidePeriodDefect hPF hB RA, integral_sidePeriodDefect hPF hB RB]
  ring

theorem ae_rectangle_defect_bounds {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (za zb : ℤ × ℤ) (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ (g.s : ℝ)/1000) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      (∀ p : SIPath, rectangleFirst g RA RB za zb q = some p →
        0 ≤ walkDefect B q.1 p.walk ∧ walkDefect B q.1 p.walk ≤ firstDefectBound g RA RB B za q) ∧
      (∀ p : SIPath, rectangleSecond g RA RB za zb q = some p →
        0 ≤ walkDefect B q.1 p.walk ∧ walkDefect B q.1 p.walk ≤ secondDefectBound g RA RB B zb q) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  let za' := (200 : ℤ) • za
  let zb' := (200 : ℤ) • zb
  have hfst : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P := measurePreserving_fst
  have hA := measurePreserving_inputShift hPF U za'
  have hB' := measurePreserving_inputShift hPF U zb'
  have hdom := hfst.quasiMeasurePreserving.ae hB.ae_edge_domination
  have hident := hfst.quasiMeasurePreserving.ae hB.identities
  filter_upwards [hdom, hident, hA.quasiMeasurePreserving.ae hdom,
    hB'.quasiMeasurePreserving.ae hdom, RA.tracking, RB.tracking,
    hA.quasiMeasurePreserving.ae RB.tracking, hB'.quasiMeasurePreserving.ae RA.tracking]
    with q hω hcal hωA hωB hRA hRB hRBA hRAB
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs := road_s_bounds g
  have hsmall : 3*((g.s : ℝ)/1000) < 1/2 := by linarith only [hs.2]
  have bound (d : Plane) (R : AdmissibleRoad P n g.frame d ((g.s : ℝ)/1000) U)
      (o : Config × (U.Index → U.Sample)) (c : Fin 2) (hd : g.frame d c = 1)
      (htrack : ∀ u, ‖g.frame ((1/(n : ℝ)) • walkPoint (R.rule o) u - (R.rule o).1.2 u • d)‖ ≤ (g.s : ℝ)/1000)
      (hdom : ∀ u v (huv : grid.Adj u v), |B o.1 0 v - B o.1 0 u| ≤ (o.1 ⟨s(u,v), huv⟩ : ℝ)) :
      walkDefect B o.1 (recordWalk (R.rule o) (-1/2) (200+1/2)).walk ≤ sidePeriodDefect B R o := by
    apply sideRecord_defect_le_sum_periodDefect B R o
      (fun k => (le_abs_self _).trans (hdom _ _ ((R.rule o).2.1 k))) hsmall
    intro k
    have hh := clock_step_le_of_tracking (R.rule o) g.frame d 0 hn c hd
      (by simpa only [zero_add] using htrack) k
    linarith only [hh, hscale]
  have hA0 : g.frame (directionA g) 0 = 1 := by rw [frame_directionA]; norm_num
  have hB1 : g.frame (directionB g) 1 = 1 := by rw [frame_directionB]; norm_num
  have hba := bound _ RA q 0 hA0 hRA hω
  have hbb := bound _ RB q 1 hB1 hRB hω
  have hbr := bound _ RB (inputShift U za' q) 1 hB1 hRBA hωA
  have hbt := bound _ RA (inputShift U zb' q) 0 hA0 hRAB hωB
  have hbr' : walkDefect B q.1 (recordWalk (translatedRule RB za' q) (-1/2) (200+1/2)).walk ≤
      sidePeriodDefect B RB (inputShift U za' q) := by
    rw [translatedRule, recordWalk_defect_translate hcal.1 hcal.2.2]
    exact hbr
  have hbt' : walkDefect B q.1 (recordWalk (translatedRule RA zb' q) (-1/2) (200+1/2)).walk ≤
      sidePeriodDefect B RA (inputShift U zb' q) := by
    rw [translatedRule, recordWalk_defect_translate hcal.1 hcal.2.2]
    exact hbt
  constructor
  · intro p hp
    exact ⟨walkDefect_nonneg_of_edge_domination (fun u v huv => (le_abs_self _).trans (hω u v huv)) p.walk,
      (routeFromCorners_defect_le (fun u v huv => (le_abs_self _).trans (hω u v huv)) hp).trans
        (add_le_add hba hbr')⟩
  · intro p hp
    exact ⟨walkDefect_nonneg_of_edge_domination (fun u v huv => (le_abs_self _).trans (hω u v huv)) p.walk,
      (routeFromCorners_defect_le (fun u v huv => (le_abs_self _).trans (hω u v huv)) hp).trans
        (add_le_add hbb hbt')⟩

end AhlbergHoffman.Strict.Roads
