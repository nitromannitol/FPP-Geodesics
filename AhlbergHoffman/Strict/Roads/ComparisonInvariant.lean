/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.IsolatedRectangle

/-! # Recomputing the comparison route after a central edit

The entire second route and its
endpoints are unchanged pointwise when the edited weights lie in the finite
central region. This uses the locality of the record on all inputs.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

theorem roadRecord_eq_of_off_region_eq {P : MeasureTheory.Measure Config}
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) {a b : ℝ} (hab : a ≤ b)
    (E : Finset Edge) (hex : ∀ e ∈ nominalTubeEdges n frame d a b, e ∉ E)
    {ω ω' : Config} (hω : ∀ e ∉ E, ω e = ω' e) (u : U.Index → U.Sample) :
    roadRecord (R.rule (ω, u)) a b hab = roadRecord (R.rule (ω', u)) a b hab := by
  apply roadRecord_eq_of_tube_inputs_eq R hab ω ω' u u
  · intro e he
    exact hω e (hex e he)
  · intro i _
    rfl

theorem rectangleSecond_eq_of_off_region_eq
    {P : MeasureTheory.Measure Config} [MeasureTheory.IsProbabilityMeasure P]
    {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) {n : ℕ+} {U : PrivateField}
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (hza : toPlane za = (n : ℝ) • directionA g)
    (hzb : toPlane zb = (n : ℝ) • directionB g)
    {ω ω' : Config} (hω : ∀ e ∉ siRegionEdges (rectangleRegion g n za), ω e = ω' e)
    (u : U.Index → U.Sample) :
    rectangleSecond g RA RB za zb (ω, u) = rectangleSecond g RA RB za zb (ω', u) := by
  have hleft (a b : ℝ) (hab : a ≤ b) :
      roadRecord (RB.rule (ω, u)) a b hab = roadRecord (RB.rule (ω', u)) a b hab := by
    apply roadRecord_eq_of_off_region_eq RB hab _ ?_ hω u
    intro e he hregion
    exact rectangleRegion_left_excludes g n za hza hregion he
  have htop (a b : ℝ) (hab : a ≤ b) :
      roadRecord (translatedRule RA ((200 : ℤ) • zb) (ω, u)) a b hab =
        roadRecord (translatedRule RA ((200 : ℤ) • zb) (ω', u)) a b hab := by
    apply translatedRule_record_eq_of_inputs_eq RA _ hab ω ω' u
    intro e he
    apply hω
    intro hregion
    exact rectangleRegion_top_excludes g n za hza zb hzb hregion he
  have hright (a b : ℝ) (hab : a ≤ b) :
      roadRecord (translatedRule RB ((200 : ℤ) • za) (ω, u)) a b hab =
        roadRecord (translatedRule RB ((200 : ℤ) • za) (ω', u)) a b hab := by
    apply translatedRule_record_eq_of_inputs_eq RB _ hab ω ω' u
    intro e he
    apply hω
    intro hregion
    exact rectangleRegion_right_excludes g n za hza hregion he
  have hbottom : roadRecord (RA.rule (ω, u)) (0-4*((g.s : ℝ)/1000)) (0+4*((g.s : ℝ)/1000))
      (by have hs := (road_s_bounds g).1; linarith only [hs]) =
      roadRecord (RA.rule (ω', u)) (0-4*((g.s : ℝ)/1000)) (0+4*((g.s : ℝ)/1000))
        (by have hs := (road_s_bounds g).1; linarith only [hs]) := by
    apply roadRecord_eq_of_off_region_eq RA _ _ ?_ hω u
    intro e he hregion
    exact rectangleRegion_bottom_corner_excludes g n za hza hregion he
  have hr : 0 < (g.s : ℝ)/1000 := div_pos (road_s_bounds g).1 (by norm_num)
  apply secondRoadRoute_eq_of_records_eq (hleft _ _ (by norm_num)) (htop _ _ (by norm_num))
  · exact cornerVertex_eq_of_records_eq (by linarith only [hr]) (by linarith only [hr])
      hbottom (hleft _ _ (by linarith only [hr]))
  · exact cornerVertex_eq_of_records_eq (by linarith only [hr]) (by linarith only [hr])
      (htop _ _ (by linarith only [hr])) (hleft _ _ (by linarith only [hr]))
  · exact cornerVertex_eq_of_records_eq (by linarith only [hr]) (by linarith only [hr])
      (htop _ _ (by linarith only [hr])) (hright _ _ (by linarith only [hr]))

end AhlbergHoffman.Strict.Roads
