/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Measurable
public import AhlbergHoffman.Strict.Percolation.Paths.Tails
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The measurable long-cheap-path events and the sum of their tails

The sum of the indicators of the nested events has finite expectation under an exponential
cheap-path bound.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- Some self-avoiding path from zero of length at least `m` costs at most `ε` per edge. -/
def cheapPathEvent (M : ℝ≥0∞) (ε : ℝ) (m : ℕ) : Set Config :=
  {ω | ∃ v : ℤ × ℤ, ∃ path : grid.Walk 0 v,
    path.IsPath ∧ m ≤ path.length ∧ clippedWalkCost ω M path ≤ ε * path.length}

theorem measurableSet_cheapPathEvent (M : ℝ≥0∞) (ε : ℝ) (m : ℕ) :
    MeasurableSet (cheapPathEvent M ε m) := by
  rw [cheapPathEvent, measurableSet_setOfPred]
  refine Measurable.exists fun v => Measurable.exists fun path =>
    measurable_const.and (measurable_const.and ?_)
  exact measurableSet_setOfPred.mp
    (measurableSet_le (measurable_clippedWalkCost M path) measurable_const)

/-- The number of positive integer length thresholds admitting a cheap path, possibly infinite. -/
def cheapLength (M : ℝ≥0∞) (ε : ℝ) (ω : Config) : ℝ≥0∞ :=
  ∑' k : ℕ, (cheapPathEvent M ε (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω

/-- A cheap path witnesses every threshold up to its actual length. -/
theorem length_le_cheapLength {ω : Config} {M : ℝ≥0∞} {ε : ℝ} {v : ℤ × ℤ}
    (path : grid.Walk 0 v) (hpath : path.IsPath)
    (hcheap : clippedWalkCost ω M path ≤ ε * path.length) :
    (path.length : ℝ≥0∞) ≤ cheapLength M ε ω := by
  have hsum : ∑ k ∈ Finset.range path.length,
      (cheapPathEvent M ε (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω = path.length := by
    have hind : ∀ k ∈ Finset.range path.length,
        (cheapPathEvent M ε (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
      intro k hk
      rw [Set.indicator_of_mem]
      exact ⟨v, path, hpath, by simp only [Finset.mem_range] at hk; omega, hcheap⟩
    rw [Finset.sum_congr rfl hind]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [cheapLength, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le (Finset.range path.length) hsum.ge

variable {P : Measure Config}

/-- The exact integral identity for the sum of the cheap-path indicators. -/
theorem lintegral_cheapLength (M : ℝ≥0∞) (ε : ℝ) :
    ∫⁻ ω, cheapLength M ε ω ∂P = ∑' k : ℕ, P (cheapPathEvent M ε (k + 1)) := by
  change (∫⁻ ω, ∑' k : ℕ,
    (cheapPathEvent M ε (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = _
  rw [lintegral_tsum]
  · exact tsum_congr fun k => lintegral_indicator_one (measurableSet_cheapPathEvent M ε _)
  · exact fun k => (measurable_const.indicator (measurableSet_cheapPathEvent M ε _)).aemeasurable

/-- Summing a cheap-path exponential tail gives a uniform finite expected threshold count. -/
theorem lintegral_cheapLength_le {M : ℝ≥0∞} {ε C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m))) :
    ∫⁻ ω, cheapLength M ε ω ∂P ≤ ENNReal.ofReal (C / (1 - Real.exp (-c))) := by
  rw [lintegral_cheapLength]
  calc
    ∑' k : ℕ, P (cheapPathEvent M ε (k + 1)) ≤
        ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-c * k)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (hbound (k + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hc]
    _ = ENNReal.ofReal (C / (1 - Real.exp (-c))) := by
      simp_rw [ENNReal.ofReal_mul hC]
      rw [ENNReal.tsum_mul_left]
      have hsum := Percolation.tsum_exp_tail c hc 0
      simp only [zero_add, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hsum
      simp_rw [neg_mul]
      rw [hsum, ← ENNReal.ofReal_mul hC, div_eq_mul_inv]

end AhlbergHoffman.Strict.MI
