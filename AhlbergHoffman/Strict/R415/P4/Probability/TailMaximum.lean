/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.TailLayerCake
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Layer-cake domination of selected tails for an arbitrary fixed list family -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

def listMarkedCount {Ω ι : Type*} (I : ι → Ω → Bool) (l : List ι) (ω : Ω) : ℕ :=
  (l.filter (fun z => I z ω)).length

theorem listMarkedCount_cons {Ω ι : Type*} (I : ι → Ω → Bool) (z : ι) (l : List ι) (ω : Ω) :
    listMarkedCount I (z :: l) ω = (if I z ω = true then 1 else 0) + listMarkedCount I l ω := by
  cases h : I z ω <;> simp [listMarkedCount, h, Nat.add_comm]

theorem measurable_listMarkedCount {Ω ι : Type*} [MeasurableSpace Ω]
    (I : ι → Ω → Bool) (hI : ∀ z, Measurable (I z)) (l : List ι) :
    Measurable (listMarkedCount I l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have heq : listMarkedCount I (z :: l) = fun ω =>
        (if I z ω = true then 1 else 0) + listMarkedCount I l ω := funext (listMarkedCount_cons I z l)
    rw [heq]
    have hm : Measurable (fun ω => if I z ω = true then (1 : ℕ) else 0) :=
      measurable_const.piecewise ((hI z) (measurableSet_singleton true)) measurable_const
    exact hm.add ih

def thresholdField {Ω ι : Type*} (U : ι → Ω → ℝ≥0) (t : ℝ) (z : ι) (ω : Ω) : Bool :=
  decide (t < (U z ω : ℝ))

theorem measurable_thresholdField {Ω ι : Type*} [MeasurableSpace Ω]
    (U : ι → Ω → ℝ≥0) (hU : ∀ z, Measurable (U z)) (t : ℝ) (z : ι) :
    Measurable (thresholdField U t z) := by
  apply measurable_to_bool
  have hm : Measurable (fun ω => (U z ω : ℝ)) := by
    simpa only [Function.comp_def] using measurable_coe_nnreal_real.comp (hU z)
  simpa only [thresholdField, Set.preimage, mem_singleton_iff, decide_eq_true_eq] using
    measurableSet_lt measurable_const hm

def admissibleMarkedMaximum {Ω ι : Type*} [DecidableEq ι]
    (I : ι → Ω → Bool) (P : List ι → Prop) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ l : List ι, if P l then (listMarkedCount I l.dedup ω : ℝ≥0∞) else 0

def admissibleTailMaximum {Ω ι : Type*} [DecidableEq ι]
    (U : ι → Ω → ℝ≥0) (P : List ι → Prop) (T : ℝ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ l : List ι, if P l then
    (l.dedup.map (fun z => if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0)).sum else 0

theorem measurable_admissibleMarkedMaximum {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [DecidableEq ι] (I : ι → Ω → Bool) (hI : ∀ z, Measurable (I z))
    (P : List ι → Prop) : Measurable (admissibleMarkedMaximum I P) := by
  classical
  apply Measurable.iSup
  intro l
  by_cases hl : P l
  · simp only [ite_eq_left hl]
    simpa only [Function.comp_def] using
      (measurable_of_countable (f := fun m : ℕ => (m : ℝ≥0∞))).comp (measurable_listMarkedCount I hI l.dedup)
  · simp only [ite_eq_right hl]
    exact measurable_const

theorem list_tail_layercake {Ω ι : Type*} (U : ι → Ω → ℝ≥0) (l : List ι)
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    (l.map (fun z => if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0)).sum =
      ENNReal.ofReal T * (listMarkedCount (thresholdField U T) l ω : ℝ≥0∞) +
        ∫⁻ t in Ioi T, (listMarkedCount (thresholdField U t) l ω : ℝ≥0∞) := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, listMarkedCount, List.filter_nil, List.length_nil,
      Nat.cast_zero, mul_zero, lintegral_zero, add_zero]
  | cons z l ih =>
    have hm : Measurable (fun t : ℝ => if t < (U z ω : ℝ) then (1 : ℝ≥0∞) else 0) :=
      measurable_const.piecewise measurableSet_Iio measurable_const
    have heq (t : ℝ) : (listMarkedCount (thresholdField U t) (z :: l) ω : ℝ≥0∞) =
        (if t < (U z ω : ℝ) then 1 else 0) + (listMarkedCount (thresholdField U t) l ω : ℝ≥0∞) := by
      rw [listMarkedCount_cons, Nat.cast_add]
      simp only [thresholdField, decide_eq_true_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [heq]
    rw [List.map_cons, List.sum_cons, strict_tail_layercake _ hT, ih,
      lintegral_add_left hm, mul_add]
    ac_rfl

theorem admissibleTailMaximum_le_layercake {Ω ι : Type*} [DecidableEq ι]
    (U : ι → Ω → ℝ≥0) (P : List ι → Prop) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    admissibleTailMaximum U P T ω ≤
      ENNReal.ofReal T * admissibleMarkedMaximum (thresholdField U T) P ω +
        ∫⁻ t in Ioi T, admissibleMarkedMaximum (thresholdField U t) P ω := by
  classical
  apply iSup_le
  intro l
  by_cases hl : P l
  · rw [ite_eq_left hl, list_tail_layercake U l.dedup hT ω]
    apply add_le_add
    · apply mul_le_mul' le_rfl
      exact le_iSup_of_le l (by rw [ite_eq_left hl])
    · apply lintegral_mono
      intro t
      exact le_iSup_of_le l (by rw [ite_eq_left hl])
  · rw [ite_eq_right hl]
    exact zero_le

end AhlbergHoffman.Strict.R415.P4
