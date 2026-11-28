/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.ComparisonEdges

/-! # Both the comparison rule and its physical cost survive the edit

The assertion holds on one original
event for every configuration edited in the central finite edge set.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

theorem ae_rectangleSecond_unchanged {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) {n : ℕ+} {U : PrivateField}
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (hza : toPlane za = (n : ℝ) • directionA g)
    (hzb : toPlane zb = (n : ℝ) • directionB g) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ ω' : Config,
      (∀ e ∉ siRegionEdges (rectangleRegion g n za), q.1 e = ω' e) →
        rectangleSecond g RA RB za zb (ω', q.2) = rectangleSecond g RA RB za zb q ∧
          ∀ p : SIPath, rectangleSecond g RA RB za zb q = some p →
            walkCost ω' p.walk = walkCost q.1 p.walk := by
  let := U.sampleMeasurable
  have hmp := measurePreserving_inputShift hPF U ((200 : ℤ) • zb)
  filter_upwards [RB.tracking, hmp.quasiMeasurePreserving.ae RA.tracking] with q hleft htop
  intro ω' hω
  refine ⟨(rectangleSecond_eq_of_off_region_eq g RA RB za zb hza hzb hω q.2).symm, ?_⟩
  intro p hp
  have hedge := secondRoadRoute_edges_outside_region g za zb hza hzb
    (RA.rule q) (translatedRule RB ((200 : ℤ) • za) q) (RB.rule q)
    (RA.rule (inputShift U ((200 : ℤ) • zb) q)) hleft htop hp
  apply (walkCost_eq_of_dart_weights_eq p.walk ?_).symm
  intro d hd
  exact hω _ (hedge d hd)

end AhlbergHoffman.Strict.Roads
