/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Rescaling.Road
public import AhlbergHoffman.Strict.R415.P10.Infimum.RoadPairs
public import AhlbergHoffman.Strict.Roads.Tracking
import Mathlib.Tactic

/-! # Exact physical means after rescaling

Tracking and finite physical period means
imply integrability of every signed old period. A new mean is the sum of `D`
old means. Both output roads share exactly the same physical private field.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.P10

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r L : ℝ} {U : PrivateField}

local instance meansSampleMeasurable (U : PrivateField) : MeasurableSpace U.Sample := U.sampleMeasurable

theorem RoadWithInputRadius.integrable_linear_cut (R : RoadWithInputRadius P n frame d r L U)
    (h : Plane →L[ℝ] ℝ) (t : ℝ) :
    Integrable (fun q => h (walkPoint (R.rule q) (cutParameter (R.rule q) t)))
      (P.prod (Measure.infinitePi U.law)) := by
  have (i : U.Index) : IsProbabilityMeasure (U.law i) := U.probability i
  have hR : Measurable R.rule := R.measurable_rule.subtype_mk
  have ht : Measurable (fun q => cutParameter (R.rule q) t) :=
    P1.measurable_cutParameter.comp (hR.prodMk measurable_const)
  have hm := h.continuous.measurable.comp (P1.measurable_walkPoint.comp (hR.prodMk ht))
  apply (integrable_const (‖h‖*((n : ℝ)*(‖frame.symm.toContinuousLinearMap‖*|r|+|t| *‖d‖)))).mono' hm.aestronglyMeasurable
  filter_upwards [R.tracking] with q hq
  have hh := hq (cutParameter (R.rule q) t)
  rw [P1.clock_cutParameter] at hh
  exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Roads.norm_le_of_tracking frame d r t hh) (norm_nonneg _))

theorem RoadWithInputRadius.integrable_signedPeriod (R : RoadWithInputRadius P n frame d r L U)
    (h : Plane →L[ℝ] ℝ) (i : ℤ) :
    Integrable (fun q => ruleSignedPeriod h q.1 (R.rule q) i) (P.prod (Measure.infinitePi U.law)) := by
  have ht := ((R.integrable_linear_cut h ((i+1 : ℤ) : ℝ)).sub (R.integrable_linear_cut h (i : ℝ)))
  have heq : (fun q => h (walkPoint (R.rule q) (cutParameter (R.rule q) ((i+1 : ℤ) : ℝ)))-
      h (walkPoint (R.rule q) (cutParameter (R.rule q) i))) =
      fun q => h (walkPoint (R.rule q) (cutParameter (R.rule q) ((i+1 : ℤ) : ℝ))-
        walkPoint (R.rule q) (cutParameter (R.rule q) i)) := by
    funext q
    rw [map_sub]
  have ht' : Integrable (fun q => h (walkPoint (R.rule q) (cutParameter (R.rule q) ((i+1 : ℤ) : ℝ)))-
      h (walkPoint (R.rule q) (cutParameter (R.rule q) i))) (P.prod (Measure.infinitePi U.law)) := ht
  rw [heq] at ht'
  exact (R.finite_period_mean i).sub ht'

/-- The final rescaled pair is in the exact admissible class. The
mean hypothesis concerns every old actual cut period; it must be derived
from stationary charges and the endpoint-remainder accounting. -/
theorem exists_rescaled_roadPair {μ : PlaneNorm} (f : FlatFace μ) (g : RoadGeometry f)
    (D : ℕ+) (CTr ROut rate β : ℝ)
    (hD : 1000*CTr ≤ (D : ℝ)) (hL : ROut ≤ 10*(D : ℝ))
    (RA : RoadWithInputRadius P n g.frame (Roads.directionA g) (CTr*(g.s : ℝ)) ROut U)
    (RB : RoadWithInputRadius P n g.frame (Roads.directionB g) (CTr*(g.s : ℝ)) ROut U)
    (hA : ∀ i, (∫ q, ruleSignedPeriod f.h q.1 (RA.rule q) i ∂P.prod (Measure.infinitePi U.law)) ≤ rate*β)
    (hB : ∀ i, (∫ q, ruleSignedPeriod f.h q.1 (RB.rule q) i ∂P.prod (Measure.infinitePi U.law)) ≤ rate*β) :
    ∃ rOut : RoadPair P f g (D*n), pairMean P f g (D*n) rOut ≤ ((D : ℝ)*rate)*β := by
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hr : CTr*(g.s : ℝ) ≤ (D : ℝ)*((g.s : ℝ)/1000) := by
    have hh := mul_le_mul_of_nonneg_right hD hs.le
    nlinarith only [hh]
  let A := RA.rescale D ((g.s : ℝ)/1000) hr hL
  let B := RB.rescale D ((g.s : ℝ)/1000) hr hL
  refine ⟨⟨U,A,B⟩,?_⟩
  have hmeanA := integral_grouped_signedPeriod_le (P.prod (Measure.infinitePi U.law)) f.h Prod.fst RA.rule D 0 (rate*β)
    (RA.integrable_signedPeriod f.h) hA
  have hmeanB := integral_grouped_signedPeriod_le (P.prod (Measure.infinitePi U.law)) f.h Prod.fst RB.rule D 0 (rate*β)
    (RB.integrable_signedPeriod f.h) hB
  change max _ _ ≤ _
  apply max_le
  · simpa only [A,RoadWithInputRadius.rescale,ruleSignedPeriod,Int.cast_zero,
      Int.cast_one,zero_add,mul_assoc] using hmeanA.2
  · simpa only [B,RoadWithInputRadius.rescale,ruleSignedPeriod,Int.cast_zero,
      Int.cast_one,zero_add,mul_assoc] using hmeanB.2

end AhlbergHoffman.Strict.R415.P10
