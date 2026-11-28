/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Link tails from a matched clipped mean

For `0 < K ≤ M`, pointwise `K 1{y > K} ≤ clip_{M,M}(y) + y⁻`, where `clip_{M,M}(y) = max(-M,
min(y, M))` and `y⁻ = max(-y, 0)`. Integrating (Markov), `K P(X > K) ≤ E clip(X) + E X⁻`
(`measure_gt_le_of_clip`). A variable with the same law has the same tail
(`link_tail_of_clip`).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

/-- `K 1{y > K} ≤ clip_{M,M}(y) + y⁻` for `0 < K ≤ M`. -/
theorem cap_indicator_le_clip {K M y : ℝ} (hK : 0 < K) (hKM : K ≤ M) :
    (if K < y then K else 0) ≤ max (-M) (min y M) + max (-y) 0 := by
  have h3 : 0 ≤ max (-y) 0 := le_max_right _ _
  split_ifs with h
  · have h1 : K ≤ min y M := le_min h.le hKM
    have h2 : min y M ≤ max (-M) (min y M) := le_max_right _ _
    linarith
  · by_cases hy : 0 ≤ y
    · have h1 : 0 ≤ min y M := le_min hy (by linarith)
      have h2 : min y M ≤ max (-M) (min y M) := le_max_right _ _
      linarith
    · have h1 : min y M = y := min_eq_left (by linarith)
      have h2 : y ≤ max (-M) (min y M) := by rw [h1]; exact le_max_right _ _
      have h4 : -y ≤ max (-y) 0 := le_max_left _ _
      linarith

/-- **Markov's inequality for the clipped variable.** -/
theorem measure_gt_le_of_clip {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX : Measurable X) {K M ζ CN : ℝ} (hK : 0 < K)
    (hKM : K ≤ M) (hint : Integrable (fun ω => max (-(X ω)) 0) Q)
    (hclip : (∫ ω, max (-M) (min (X ω) M) ∂Q) ≤ ζ)
    (hneg : (∫ ω, max (-(X ω)) 0 ∂Q) ≤ CN) :
    Q {ω | K < X ω} ≤ ENNReal.ofReal ((ζ + CN) / K) := by
  have hs : MeasurableSet {ω | K < X ω} := measurableSet_lt measurable_const hX
  have hM : 0 ≤ M := by linarith
  have hclipm : Measurable fun ω => max (-M) (min (X ω) M) :=
    measurable_const.max (hX.min measurable_const)
  have hclipi : Integrable (fun ω => max (-M) (min (X ω) M)) Q := by
    refine (integrable_const M).mono' hclipm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hind : Integrable ({ω | K < X ω}.indicator fun _ => K) Q :=
    (integrable_const K).indicator hs
  have hpt : ∀ ω, {ω | K < X ω}.indicator (fun _ => K) ω ≤
      max (-M) (min (X ω) M) + max (-(X ω)) 0 := by
    intro ω
    have h := cap_indicator_le_clip (y := X ω) hK hKM
    by_cases hω : K < X ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | K < X ω} from hω)]
      rwa [ite_eq_left hω] at h
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | K < X ω} from hω)]
      rwa [ite_eq_right hω] at h
  have hle : (∫ ω, {ω | K < X ω}.indicator (fun _ => K) ω ∂Q) ≤
      ∫ ω, (max (-M) (min (X ω) M) + max (-(X ω)) 0) ∂Q :=
    integral_mono hind (hclipi.add hint) hpt
  rw [integral_indicator_const K hs, integral_add hclipi hint, smul_eq_mul] at hle
  have hreal : (Q {ω | K < X ω}).toReal ≤ (ζ + CN) / K := by
    rw [le_div_iff₀ hK]
    rw [measureReal_def] at hle
    linarith
  calc Q {ω | K < X ω} = ENNReal.ofReal (Q {ω | K < X ω}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
    _ ≤ ENNReal.ofReal ((ζ + CN) / K) := ENNReal.ofReal_le_ofReal hreal

/-- **A variable with the law of `X` has the tail of `X`.** -/
theorem link_tail_of_clip {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hlaw : Q.map Y = Q.map X) {K M ζ CN : ℝ} (hK : 0 < K) (hKM : K ≤ M)
    (hint : Integrable (fun ω => max (-(X ω)) 0) Q)
    (hclip : (∫ ω, max (-M) (min (X ω) M) ∂Q) ≤ ζ)
    (hneg : (∫ ω, max (-(X ω)) 0 ∂Q) ≤ CN) :
    Q {ω | K < Y ω} ≤ ENNReal.ofReal ((ζ + CN) / K) := by
  have e1 : Q {ω | K < Y ω} = Q.map Y (Set.Ioi K) := by
    rw [Measure.map_apply hY measurableSet_Ioi]
    rfl
  have e2 : Q.map X (Set.Ioi K) = Q {ω | K < X ω} := by
    rw [Measure.map_apply hX measurableSet_Ioi]
    rfl
  rw [e1, hlaw, e2]
  exact measure_gt_le_of_clip Q hX hK hKM hint hclip hneg

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
