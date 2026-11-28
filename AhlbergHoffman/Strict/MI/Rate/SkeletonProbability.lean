/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.Sphere
public import AhlbergHoffman.R413.Glue.Events
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential skeleton probabilities and Borel–Cantelli

The finite menu consists of full portion displacements. The tested walks need only be pairwise
edge-disjoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

def skeletonStart {m : ℕ} (y : Fin m → ℤ × ℤ) (i : Fin m) : ℤ × ℤ :=
  ((List.ofFn y).take i.val).sum

def skeletonEnd {m : ℕ} (y : Fin m → ℤ × ℤ) (i : Fin m) : ℤ × ℤ := skeletonStart y i + y i

/-- Some prescribed positive fraction of the `m` full portions is strictly cheap. -/
def badSkeletonEvent (S : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → ℝ) (t δ : ℝ) (m : ℕ) : Set Config :=
  ⋃ y : Fin m → S, badPortionsEvent
    (skeletonStart (fun i => (y i).val)) (skeletonEnd (fun i => (y i).val))
    (fun i => g (y i).val - t) ⌈δ * m⌉₊

theorem measure_passageTime_lt_eq {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (u v : ℤ × ℤ) (s : ℝ) :
    P {ω | (passageTime ω u v : ℝ) < s} =
      P {ω | (passageTime ω 0 (v - u) : ℝ) < s} := by
  have heq : {ω | (passageTime ω u v : ℝ) < s} =
      (fun ω : Config => ω ∘ Bridge.edgeShift u) ⁻¹' {ω | (passageTime ω 0 (v - u) : ℝ) < s} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, R413.passageTime_shift, sub_add_cancel]
  rw [heq, R413.measure_preimage_comp_edgeShift hP]

theorem measure_badSkeletonEvent_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (S : Finset (ℤ × ℤ))
    (g : (ℤ × ℤ) → ℝ) (t δ : ℝ) (m : ℕ) (q : ℝ≥0∞)
    (hq : ∀ y ∈ S, P {ω | (passageTime ω 0 y : ℝ) < g y - t} ≤ q) :
    P (badSkeletonEvent S g t δ m) ≤
      (S.card : ℝ≥0∞) ^ m * 2 ^ m * q ^ ⌈δ * m⌉₊ := by
  classical
  have h := measure_exists_badPortions_le hP
    (fun y : Fin m → S => skeletonStart (fun i => (y i).val))
    (fun y : Fin m → S => skeletonEnd (fun i => (y i).val))
    (fun y i => g (y i).val - t) ⌈δ * m⌉₊ q (fun y i => ?_)
  · simpa only [badSkeletonEvent, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_pow] using h
  · rw [measure_passageTime_lt_eq hP]
    have heq : skeletonEnd (fun i => (y i).val) i - skeletonStart (fun i => (y i).val) i = (y i).val := by
      unfold skeletonEnd
      abel
    rw [heq]
    exact hq _ (y i).property

/-- The ceiling in the number of bad portions improves the exponential bound. -/
theorem measure_badSkeletonEvent_exp_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (S : Finset (ℤ × ℤ))
    (g : (ℤ × ℤ) → ℝ) (t : ℝ) {δ a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ y ∈ S, P {ω | (passageTime ω 0 y : ℝ) < g y - t} ≤ ENNReal.ofReal (Real.exp (-a)))
    (m : ℕ) : P (badSkeletonEvent S g t δ m) ≤
      ENNReal.ofReal ((2 * S.card * Real.exp (-a * δ)) ^ m) := by
  refine (measure_badSkeletonEvent_le hP S g t δ m _ hq).trans ?_
  have htwo : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [htwo, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk : δ * (m : ℝ) ≤ (⌈δ * m⌉₊ : ℝ) := Nat.le_ceil _
  have he : (Real.exp (-a)) ^ ⌈δ * m⌉₊ ≤ (Real.exp (-a * δ)) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hh := mul_le_mul_of_nonpos_left hk (neg_nonpos.2 ha)
    linarith only [hh]
  calc ((S.card : ℝ) ^ m * 2 ^ m) * Real.exp (-a) ^ ⌈δ * m⌉₊ ≤
        ((S.card : ℝ) ^ m * 2 ^ m) * (Real.exp (-a * δ)) ^ m :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- Once the single-scale branching factor is below one, all sufficiently long
skeletons have fewer than the prescribed fraction of bad portions, almost surely. -/
theorem ae_eventually_not_badSkeletonEvent {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (S : Finset (ℤ × ℤ))
    (g : (ℤ × ℤ) → ℝ) (t : ℝ) {δ a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ y ∈ S, P {ω | (passageTime ω 0 y : ℝ) < g y - t} ≤ ENNReal.ofReal (Real.exp (-a)))
    (hbase : 2 * S.card * Real.exp (-a * δ) < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ω ∉ badSkeletonEvent S g t δ m := by
  apply ae_eventually_notMem
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum (fun m => measure_badSkeletonEvent_exp_le hP S g t ha hq m)).trans_lt ?_
  apply Summable.tsum_ofReal_lt_top
  apply summable_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hbase

end AhlbergHoffman.Strict.Rate
