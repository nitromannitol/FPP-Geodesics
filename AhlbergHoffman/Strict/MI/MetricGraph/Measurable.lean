/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI
public import AhlbergHoffman.R413.Travel.Lemma3
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Measurability of metric-graph passage and all-pairs deficits

Route costs are continuous functions of the configuration. Their infimum is upper
semicontinuous; the positive lower deficit and its bounded supremum are lower semicontinuous.
This handles the actual uncountable pair domain directly.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MetricGraph

theorem continuous_stepCost {x y : MetricGraphPoint} (step : MetricGraphStep x y) :
    Continuous (fun ω => metricGraphStepCost ω step) :=
  continuous_const.mul (continuous_apply _)

theorem continuous_walkCost {x y : MetricGraphPoint} (path : MetricGraphWalk x y) :
    Continuous (fun ω => metricGraphWalkCost ω path) := by
  induction path with
  | nil => exact continuous_const
  | cons step tail ih => exact (continuous_stepCost step).add ih

theorem upperSemicontinuous_passageTime (x y : MetricGraphPoint) :
    UpperSemicontinuous (fun ω => metricGraphPassageTime ω x y) :=
  upperSemicontinuous_ciInf (fun _ => OrderBot.bddBelow _)
    (fun path => (continuous_walkCost path).upperSemicontinuous)

theorem upperSemicontinuous_passageTime_real (x y : MetricGraphPoint) :
    UpperSemicontinuous (fun ω => (metricGraphPassageTime ω x y : ℝ)) :=
  NNReal.continuous_coe.comp_upperSemicontinuous
    (upperSemicontinuous_passageTime x y) (fun _ _ h => h)

theorem lowerSemicontinuous_pairDeficit (μ : PlaneNorm) (x y : MetricGraphPoint) :
    LowerSemicontinuous (fun ω => max (μ.1 (y.val - x.val) -
      (metricGraphPassageTime ω x y : ℝ)) 0) := by
  apply (continuous_const.sub continuous_id |>.max continuous_const).comp_upperSemicontinuous_antitone
    (upperSemicontinuous_passageTime_real x y)
  intro a b hab
  exact max_le_max (sub_le_sub_left hab _) le_rfl

theorem bddAbove_pairDeficits (μ : PlaneNorm) (ω : Config) (n : ℕ) (b C₀ : ℝ) :
    BddAbove (range (fun xy : MetricGraphPairs n b C₀ =>
      max (μ.1 (xy.val.2.val - xy.val.1.val) -
        (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ)) 0)) := by
  obtain ⟨B, hB, hμ⟩ := Convex.exists_le_mul_norm μ.1
  refine ⟨4 * B * (n : ℝ) ^ b, ?_⟩
  rintro a ⟨xy, rfl⟩
  have hr : 0 ≤ (n : ℝ) ^ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn : ‖xy.val.2.val - xy.val.1.val‖ ≤ 4 * (n : ℝ) ^ b := by
    have hn := R413.norm_le_abs_add_abs (xy.val.2.val - xy.val.1.val)
    have h0 := abs_sub (xy.val.2.val 0) (xy.val.1.val 0)
    have h1 := abs_sub (xy.val.2.val 1) (xy.val.1.val 1)
    simp only [PiLp.sub_apply] at hn
    linarith only [hn, h0, h1, xy.property.1 0, xy.property.1 1,
      xy.property.2.1 0, xy.property.2.1 1]
  have hμ' := (hμ (xy.val.2.val - xy.val.1.val)).trans
    (mul_le_mul_of_nonneg_left hn hB)
  have hT : 0 ≤ (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) := NNReal.coe_nonneg _
  exact max_le (by linarith only [hμ', hT]) (by positivity)

theorem lowerSemicontinuous_allPairsLowerDeficit (μ : PlaneNorm) (n : ℕ) (b C₀ : ℝ) :
    LowerSemicontinuous (fun ω => allPairsLowerDeficit μ ω n b C₀) :=
  lowerSemicontinuous_ciSup (fun ω => bddAbove_pairDeficits μ ω n b C₀)
    (fun xy => lowerSemicontinuous_pairDeficit μ xy.val.1 xy.val.2)

/-- Measurability for the supremum in `MIAllPairsLower`. -/
theorem measurable_allPairsLowerDeficit (μ : PlaneNorm) (n : ℕ) (b C₀ : ℝ) :
    Measurable (fun ω => allPairsLowerDeficit μ ω n b C₀) :=
  (lowerSemicontinuous_allPairsLowerDeficit μ n b C₀).measurable

end AhlbergHoffman.Strict.MetricGraph
