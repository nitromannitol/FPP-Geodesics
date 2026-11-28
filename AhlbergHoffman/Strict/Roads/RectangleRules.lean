/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TranslatedDefect
import AhlbergHoffman.R418.Basic.Plane

/-! # Applying the two-route construction to an admissible pair

The bottom and left rules and their
two translated copies live on the same complete original product space.
Every selected finite walk and every endpoint is original-input measurable.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

open R415.P1

local instance rectangleRulesMeasurableOptionSIPath : MeasurableSpace (Option SIPath) := ⊤

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+} {U : PrivateField}
variable {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)

def rectangleFirst
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (q : Config × (U.Index → U.Sample)) : Option SIPath :=
  firstRoadRoute (RA.rule q) (translatedRule RB ((200 : ℤ) • za) q) (RB.rule q)
    (translatedRule RA ((200 : ℤ) • zb) q) ((g.s : ℝ)/1000)

def rectangleSecond
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (q : Config × (U.Index → U.Sample)) : Option SIPath :=
  secondRoadRoute (RA.rule q) (translatedRule RB ((200 : ℤ) • za) q) (RB.rule q)
    (translatedRule RA ((200 : ℤ) • zb) q) ((g.s : ℝ)/1000)

theorem scaled_period_translate {d : Plane} {z : ℤ × ℤ}
    (hz : toPlane z = (n : ℝ) • d) (i : ℤ) :
    (1/(n : ℝ)) • toPlane (i • z) = (i : ℝ) • d := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [R418.toPlane_zsmul, hz, smul_smul, smul_smul]
  congr 1
  field_simp

theorem measurable_rectangleSecond {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F)
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U) (za zb : ℤ × ℤ) :
    letI := U.sampleMeasurable
    Measurable (rectangleSecond g RA RB za zb) := by
  let := U.sampleMeasurable
  exact measurable_secondRoadRoute ((measurable_road_rule_iff _).mpr RA.measurable_rule)
    (measurable_translatedRule hPF RB _) ((measurable_road_rule_iff _).mpr RB.measurable_rule)
    (measurable_translatedRule hPF RA _) (div_pos (road_s_bounds g).1 (by norm_num))

theorem ae_rectangleRoutes_exist {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F)
    (RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U)
    (RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U)
    (za zb : ℤ × ℤ) (hza : toPlane za = (n : ℝ) • directionA g)
    (hzb : toPlane zb = (n : ℝ) • directionB g)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / (n : ℝ) ≤ (g.s : ℝ)/1000) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      (∃ p, rectangleFirst g RA RB za zb q = some p) ∧
        (∃ p, rectangleSecond g RA RB za zb q = some p) := by
  let := U.sampleMeasurable
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs := road_s_bounds g
  have hr : 0 ≤ (g.s : ℝ)/1000 := (div_pos hs.1 (by norm_num)).le
  have hr1 : (g.s : ℝ)/1000 ≤ 1/100 := by linarith only [hs.2]
  have hza' := scaled_period_translate hza (200 : ℤ)
  have hzb' := scaled_period_translate hzb (200 : ℤ)
  norm_num only [Int.cast_ofNat] at hza' hzb'
  filter_upwards [RA.tracking, RB.tracking, ae_translatedRule_tracking hPF RB ((200 : ℤ) • za),
    ae_translatedRule_tracking hPF RA ((200 : ℤ) • zb)] with q hA hB hright htop
  apply exists_twoRoadRoutes g _ _ _ _ hn hr hr1 hscale
  · simpa only [zero_smul, zero_add] using hA
  · simpa only [hza'] using hright
  · simpa only [zero_smul, zero_add] using hB
  · simpa only [hzb'] using htop

end AhlbergHoffman.Strict.Roads
