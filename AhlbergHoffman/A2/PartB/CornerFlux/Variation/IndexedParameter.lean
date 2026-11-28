/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Parameter
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Expectation

/-! # The countable formula for measurable cumulative variation -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Nonnegative cumulative variation on a countable ordered family. -/
noncomputable def indexedVariationParam (q : ℕ → ℝ) (C : ℕ → Cocycle) (a t : ℝ) : ℝ :=
  ∑' e : EdgeIndex, edgeCoeff e *
    (indexedVariation q (fun n => edgeValue (C n) e) a t).toReal

/-- On a forward interval this is exactly the cumulative parameter already
defined using ordinary signed variation. -/
theorem indexedVariationParam_eq_variationParam {q : ℕ → ℝ} {C : ℕ → Cocycle}
    {B : ℝ → Cocycle} (hB : ∀ n, B (q n) = C n) {a t : ℝ} (hat : a ≤ t) :
    indexedVariationParam q C a t = variationParam B (Set.range q) a t := by
  apply tsum_congr
  intro e
  rw [variationOnFromTo.eq_of_le _ _ hat,
    indexedVariation_eq_eVariationOn (F := fun r => edgeValue (B r) e)
      (fun n => congrArg (fun F => edgeValue F e) (hB n))]

/-- The fixed countable formula supplies actual Borel measurability. -/
theorem measurable_indexedVariationParam {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → ℕ → ℝ} {C : Ω → ℕ → Cocycle} {a t : Ω → ℝ}
    (hq : ∀ n, Measurable (fun ω => q ω n))
    (hC : ∀ n x y, Measurable (fun ω => C ω n x y))
    (ha : Measurable a) (ht : Measurable t) :
    Measurable (fun ω => indexedVariationParam (q ω) (C ω) (a ω) (t ω)) := by
  apply Measurable.tsum
  intro e
  exact measurable_const.mul ((measurable_indexedVariation hq
    (fun n => hC n e.1 (edgeHead e)) ha ht).ennreal_toReal)

/-- The majorants from the circular variation estimate bound the measurable parameter by the existing
passage budget whenever the latter series is summable. -/
theorem indexedVariationParam_le_budget {ω : Config} {q : ℕ → ℝ} {C : ℕ → Cocycle}
    (hsum : Summable (fun e : EdgeIndex =>
      edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ))) {a t : ℝ}
    (hvar : ∀ e : EdgeIndex,
      indexedVariation q (fun n => edgeValue (C n) e) a t ≤
        ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ))) :
    0 ≤ indexedVariationParam q C a t ∧
      indexedVariationParam q C a t ≤ 4 * passageTimeBudget ω := by
  have hnn (e : EdgeIndex) : 0 ≤ edgeCoeff e *
      (indexedVariation q (fun n => edgeValue (C n) e) a t).toReal :=
    mul_nonneg (edgeCoeff_pos e).le ENNReal.toReal_nonneg
  have hle (e : EdgeIndex) : edgeCoeff e *
      (indexedVariation q (fun n => edgeValue (C n) e) a t).toReal ≤
        4 * (edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvar e)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))] at h
    calc
      _ ≤ edgeCoeff e * (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) :=
        mul_le_mul_of_nonneg_left h (edgeCoeff_pos e).le
      _ = _ := by ring
  have hs := (hsum.mul_left 4).of_nonneg_of_le hnn hle
  refine ⟨tsum_nonneg hnn, ?_⟩
  exact (hs.tsum_le_tsum hle (hsum.mul_left 4)).trans_eq tsum_mul_left

/-- The pointwise variation estimate gives both integrability and the exact
expected-length upper bound, by the proved integrable passage budget. -/
theorem integrable_indexedVariationParam (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {q : Config → ℕ → ℝ} {C : Config → ℕ → Cocycle}
    {a t : Config → ℝ} (hq : ∀ n, Measurable (fun ω => q ω n))
    (hC : ∀ n x y, Measurable (fun ω => C ω n x y))
    (ha : Measurable a) (ht : Measurable t)
    (hvar : ∀ᵐ ω ∂P, ∀ e : EdgeIndex,
      indexedVariation (q ω) (fun n => edgeValue (C ω n) e) (a ω) (t ω) ≤
        ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ))) :
    Integrable (fun ω => indexedVariationParam (q ω) (C ω) (a ω) (t ω)) P ∧
      (∫ ω, indexedVariationParam (q ω) (C ω) (a ω) (t ω) ∂P) ≤
        4 * ∑' e : EdgeIndex,
          edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P := by
  obtain ⟨hbudget, hbudget_int⟩ := integrable_passageTimeBudget P hP
  have hbound : ∀ᵐ ω ∂P, 0 ≤ indexedVariationParam (q ω) (C ω) (a ω) (t ω) ∧
      indexedVariationParam (q ω) (C ω) (a ω) (t ω) ≤ 4 * passageTimeBudget ω := by
    filter_upwards [hvar, ae_summable_edgeCoeff_passageTime P hP] with ω hv hs
    exact indexedVariationParam_le_budget hs hv
  have hi : Integrable (fun ω => indexedVariationParam (q ω) (C ω) (a ω) (t ω)) P := by
    apply (hbudget.const_mul 4).mono'
      (measurable_indexedVariationParam hq hC ha ht).aestronglyMeasurable
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, 4 * passageTimeBudget ω ∂P :=
      integral_mono_ae hi (hbudget.const_mul 4) (hbound.mono fun _ h => h.2)
    _ = _ := by rw [integral_const_mul, hbudget_int]

end AhlbergHoffman.A2.PartB.CornerFlux
