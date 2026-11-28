/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.SISuccessEvent
public import AhlbergHoffman.Strict.Roads.RectangleCrossing
public import AhlbergHoffman.Strict.Roads.ComparisonCost

/-! # A successful lowering places the complete output in the route event

Every geometric and calibration
property is pulled back from the original complete input law. Only the old
first route is used as a competitor in the changed environment.
-/

@[expose] public noncomputable section

open MeasureTheory List
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

theorem ae_saving_implies_rectangle_event
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) {n : ℕ+} {U : PrivateField}
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (hza : toPlane za = (n : ℝ) • directionA g)
    (hzb : toPlane zb = (n : ℝ) • directionB g)
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P f.h B)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ (g.s : ℝ)/1000)
    (ρ : Config × (U.Index → U.Sample) → SIPath)
    (hretained : letI := U.sampleMeasurable
      ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ p : SIPath,
        rectangleFirst g RA RB za zb q = some p → (ρ q).walk.darts <+ p.walk.darts)
    {bHi aLo : ℝ≥0} (hab : aLo < bHi) (hL : F (Set.Iic aLo) ≠ 0) (ε : unitInterval) :
    letI := U.sampleMeasurable
    let E := siRegionEdges (rectangleRegion g n za)
    let saving := siGap bHi aLo / 2
    ∀ᵐ z ∂siInputLaw P (Measure.infinitePi U.law) F aLo ε E,
      z ∈ crossingSavingEvent ρ bHi E (siGap bHi aLo) →
      ¬ saving < firstDefectBound g RA RB B za z.1 + secondDefectBound g RA RB B zb z.1 →
      siOutput bHi E z ∈ routeSavingEvent (rectangleSecond g RA RB za zb) saving := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  let E := siRegionEdges (rectangleRegion g n za)
  let ν := Measure.infinitePi U.law
  let := SI.auxiliary_probability F hL ε E
  have hfst : MeasurePreserving Prod.fst (siInputLaw P ν F aLo ε E) (P.prod ν) :=
    measurePreserving_fst
  filter_upwards [hfst.quasiMeasurePreserving.ae (ae_rectangleRoutes_exist g hPF RA RB za zb hza hzb hscale),
    hfst.quasiMeasurePreserving.ae (ae_rectangle_defect_bounds g RA RB hPF hB za zb hscale),
    hfst.quasiMeasurePreserving.ae hretained,
    hfst.quasiMeasurePreserving.ae (ae_rectangleSecond_unchanged hPF g RA RB za zb hza hzb),
    SI.ae_lowered_le P ν F hab hL ε E] with z hroads hdef hkeep hcomp hmono
  intro hsuccess hsmall
  obtain ⟨p, hp⟩ := hroads.1
  obtain ⟨q, hq⟩ := hroads.2
  have hoff : ∀ e ∉ E, z.1.1 e = siLowered bHi E z e := by
    intro e he
    simp only [siLowered, dite_eq_right he]
  obtain ⟨hselector, hcost⟩ := hcomp (siLowered bHi E z) hoff
  have hs : (walkCost (siLowered bHi E z) p.walk : ℝ) ≤
      (walkCost z.1.1 p.walk : ℝ) - siGap bHi aLo :=
    walkCost_saving_of_darts_sublist z.1.1 _ hmono p.walk (ρ z.1).walk (hkeep p hp) hsuccess
  have hsmall' : walkDefect B z.1.1 p.walk + walkDefect B z.1.1 q.walk ≤ siGap bHi aLo/2 :=
    (add_le_add (hdef.1 p hp).2 (hdef.2 q hq).2).trans (le_of_not_gt hsmall)
  have hends := roadRoutes_same_endpoints hp hq
  refine ⟨q, hselector.trans hq, ?_⟩
  apply routeExcess_of_saved_competitor B z.1.1 _ p q hends (hdef.1 p hp).1 (hdef.2 q hq).1
    hsmall' ?_ (hcost q hq)
  linarith only [hs]

end AhlbergHoffman.Strict.Roads
