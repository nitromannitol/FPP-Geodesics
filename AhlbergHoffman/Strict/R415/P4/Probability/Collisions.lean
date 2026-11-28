/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Pruning
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic

/-! # Collision values and the gain from two independent large observations

Non-strict comparison of neighboring
values retains atoms; the probability events use strict thresholds.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

def collisionValue (Y : ι → Ω → ℝ≥0) (N : ι → Finset ι) (z : ι) (ω : Ω) : ℝ≥0 :=
  if ∃ w ∈ N z, Y z ω ≤ Y w ω then Y z ω else 0

omit [DecidableEq ι] in
theorem measurable_collisionValue [Countable ι] (Y : ι → Ω → ℝ≥0)
    (hY : ∀ z, Measurable (Y z)) (N : ι → Finset ι) (z : ι) :
    Measurable (collisionValue Y N z) := by
  have heq : {ω | ∃ w ∈ N z, Y z ω ≤ Y w ω} =
      ⋃ w ∈ N z, {ω | Y z ω ≤ Y w ω} := by ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  have hm : MeasurableSet {ω | ∃ w ∈ N z, Y z ω ≤ Y w ω} := by
    rw [heq]
    exact MeasurableSet.iUnion (fun w => MeasurableSet.iUnion (fun _ => measurableSet_le (hY z) (hY w)))
  exact (hY z).piecewise hm measurable_const

omit [MeasurableSpace Ω] [DecidableEq ι] in
theorem collision_event_subset (Y : ι → Ω → ℝ≥0) (N : ι → Finset ι) (z : ι) (t : ℝ≥0) :
    {ω | t < collisionValue Y N z ω} ⊆ ⋃ w ∈ N z, {ω | t < Y z ω ∧ t < Y w ω} := by
  intro ω hω
  change t < collisionValue Y N z ω at hω
  by_cases h : ∃ w ∈ N z, Y z ω ≤ Y w ω
  · have hz : t < Y z ω := by simpa only [collisionValue, ite_eq_left h] using hω
    obtain ⟨w, hw, hzw⟩ := h
    exact mem_iUnion₂.2 ⟨w, hw, hz, hz.trans_le hzw⟩
  · simp only [collisionValue, ite_eq_right h, not_lt_zero] at hω

omit [DecidableEq ι] in
theorem measure_collision_gt_le (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : ι → Ω → ℝ≥0) (hind : iIndepFun Y Q) (N : ι → Finset ι)
    (hN : ∀ z, z ∉ N z) (z : ι) (t : ℝ≥0) {p : ℝ≥0∞}
    (htail : ∀ w, Q {ω | t < Y w ω} ≤ p) :
    Q {ω | t < collisionValue Y N z ω} ≤ (N z).card * p ^ 2 := by
  have hpair w (hw : w ∈ N z) : Q {ω | t < Y z ω ∧ t < Y w ω} ≤ p ^ 2 := by
    have hne : z ≠ w := fun heq => hN z (heq.symm ▸ hw)
    have hi := hind.indepFun hne
    have heq := hi.measure_inter_preimage_eq_mul (s := Ioi t) (t := Ioi t)
      measurableSet_Ioi measurableSet_Ioi
    change Q ((Y z ⁻¹' Ioi t) ∩ (Y w ⁻¹' Ioi t)) ≤ p ^ 2
    rw [heq, pow_two]
    exact mul_le_mul' (htail z) (htail w)
  calc Q {ω | t < collisionValue Y N z ω}
      ≤ Q (⋃ w ∈ N z, {ω | t < Y z ω ∧ t < Y w ω}) := measure_mono (collision_event_subset Y N z t)
    _ ≤ ∑ w ∈ N z, Q {ω | t < Y z ω ∧ t < Y w ω} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ N z, p ^ 2 := sum_le_sum hpair
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [DecidableEq ι] in
/-- A second-power tail becomes a fourth-power tail at collisions, including
laws with atoms. The coefficient is explicit in the neighborhood size. -/
theorem measure_collision_gt_four (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : ι → Ω → ℝ≥0) (hind : iIndepFun Y Q) (N : ι → Finset ι)
    (hN : ∀ z, z ∉ N z) (z : ι) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (htail : ∀ w, Q {ω | t < (Y w ω : ℝ)} ≤ ENNReal.ofReal (C / t ^ 2)) :
    Q {ω | t < (collisionValue Y N z ω : ℝ)} ≤
      ENNReal.ofReal ((N z).card * C ^ 2 / t ^ 4) := by
  have heq : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hNN (u : ℝ≥0) : (Real.toNNReal t < u) ↔ t < (u : ℝ) := by
    rw [← NNReal.coe_lt_coe, heq]
  have htail' (w : ι) : Q {ω | Real.toNNReal t < Y w ω} ≤ ENNReal.ofReal (C / t ^ 2) := by
    simpa only [hNN] using htail w
  have h := measure_collision_gt_le Q Y hind N hN z (Real.toNNReal t) htail'
  have h' : Q {ω | t < (collisionValue Y N z ω : ℝ)} ≤ (N z).card * ENNReal.ofReal (C / t ^ 2) ^ 2 := by
    simpa only [hNN] using h
  refine h'.trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (div_nonneg hC (sq_nonneg t)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [div_pow, ← pow_mul]
  ring

omit [MeasurableSpace Ω] in
theorem collision_pruning (Y : ι → Ω → ℝ≥0) (N : ι → Finset ι)
    (hN : ∀ z w, w ∈ N z → z ∈ N w) (S : Finset ι) (ω : Ω) :
    ∃ K ⊆ S, (K : Set ι).Pairwise (fun z w => w ∉ N z) ∧
      (∑ z ∈ S, Y z ω) ≤ (∑ z ∈ K, Y z ω) + ∑ z ∈ S, collisionValue Y N z ω := by
  apply pruning_sum_le S (fun z => Y z ω) (fun z => collisionValue Y N z ω)
    (fun z w => w ∈ N z) (fun {_ _} h => hN _ _ h)
  intro z _ hz
  obtain ⟨w, _, hw, hy⟩ := hz
  have hc : ∃ w ∈ N z, Y z ω ≤ Y w ω := ⟨w, hw, hy⟩
  simp only [collisionValue, ite_eq_left hc, le_refl]

end AhlbergHoffman.Strict.R415.P4
