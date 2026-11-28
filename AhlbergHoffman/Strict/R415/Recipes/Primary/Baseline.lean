/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Estimates

/-! # The baseline competitor: a short corrected window plus two gauge switches

The baseline competitor has
defect bounded by a fixed number of complete period defects, because its endpoints lie
in fixed parameter windows. The endpoint gauge comparison costs a further `Cβ`.

With the primary-world gauge `hb` of the common baseline (its label in the primary
comparison world), `B_i β = C^b(c_i, c_{i+1}) + (hb(c_{i+1}) - g_{i+1}) - (hb(c_i) - g_i)`:
a corrected baseline window of nominal length `1 ± 2·8r`, bounded by interpolation by
three corrected baseline periods, plus the two label switches at the cut vertices.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

/-- A corrected occurrence window of nominal length at most `L ≤ 1` is bounded by `L`
times the two corrected periods it meets. -/
theorem abs_correctedOccurrenceCost_le (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (u v L E : ℝ) (huv : R.1.2 u ≤ R.1.2 v) (hlen : R.1.2 v - R.1.2 u ≤ L)
    (hL1 : L ≤ 1)
    (hE : |P2.correctedPeriod h ω R g ⌊R.1.2 u⌋| +
      |P2.correctedPeriod h ω R g (⌊R.1.2 u⌋ + 1)| ≤ E) :
    |correctedOccurrenceCost h ω R g u v| ≤ L * E := by
  have hw := P2.abs_corrected_short_window_le h ω R g u v huv (hlen.trans hL1)
  have hnn : 0 ≤ |P2.correctedPeriod h ω R g ⌊R.1.2 u⌋| +
      |P2.correctedPeriod h ω R g (⌊R.1.2 u⌋ + 1)| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    |correctedOccurrenceCost h ω R g u v| ≤ _ := by
      simpa only [correctedOccurrenceCost] using hw
    _ ≤ L * (|P2.correctedPeriod h ω R g ⌊R.1.2 u⌋| +
        |P2.correctedPeriod h ω R g (⌊R.1.2 u⌋ + 1)|) :=
      mul_le_mul_of_nonneg_right hlen hnn
    _ ≤ L * E := mul_le_mul_of_nonneg_left hE ((sub_nonneg.mpr huv).trans hlen)

theorem two_le_window_sum (C : ℤ → ℝ) (a k : ℤ) (n : ℕ) (hk : a ≤ k) (hk' : k + 1 ≤ a + n) :
    |C k| + |C (k + 1)| ≤ ∑ j ∈ Finset.Icc a (a + n), |C j| := by
  have hpair : ({k, k + 1} : Finset ℤ) ⊆ Finset.Icc a (a + n) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with rfl | rfl <;> constructor <;> omega
  have hne : k ≠ k + 1 := by omega
  calc
    _ = ∑ x ∈ ({k, k + 1} : Finset ℤ), |C x| := by rw [Finset.sum_pair hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => abs_nonneg _)

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-- The three baseline periods met by the baseline competitor of slot `i`. -/
def baselineWindow (i : ℤ) : Finset ℤ := Finset.Icc (i - 1) (i - 1 + (2 : ℕ))

end AhlbergHoffman.Strict.R415.Recipes.Primary
