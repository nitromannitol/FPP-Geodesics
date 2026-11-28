/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The primary error is bounded by a fixed window of corrected wall periods

The error `E_i` is the
sum of the two residual wall movements from the cut `c_i` to the left link center and
from the right center to `c_{i+1}`. Each movement has nominal length `s/2 ± (1+s)8r`
inside at most two marked wall periods, so the interpolation identity
bounds it by that length times the corrected periods of a fixed finite set of wall
periods. Everything here is pathwise; no measure is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

theorem meetPair_spec {R W : ParametrizedWalk} {a b c d : ℝ}
    (h : ∃ i j, P1.windowMeeting a b c d (R, W) i j) :
    P1.windowMeeting a b c d (R, W) (meetPair R W a b c d).1 (meetPair R W a b c d).2 := by
  have he : meetPair R W a b c d = P1.canonicalWindowPair a b c d ⟨(R, W), h⟩ := by
    unfold meetPair
    simp only [h, dite_true]
  rw [he]
  exact (P1.canonicalWindowPair_spec a b c d ⟨(R, W), h⟩).1

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### Clock positions of cuts and centers -/

/-! ### The pathwise bound of the residual arms -/

theorem floor_bounds_of_mem {x : ℝ} (h1 : -2 ≤ x) (h2 : x < 1) : -2 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ 0 := by
  constructor
  · exact Int.le_floor.mpr (by exact_mod_cast h1)
  · have := Int.floor_le x
    have h3 : (⌊x⌋ : ℝ) < 1 := lt_of_le_of_lt this h2
    have h4 : ⌊x⌋ < 1 := by exact_mod_cast h3
    omega

/-- One residual arm: a forward occurrence interval of nominal length at most `L ≤ 1`
starting in `[-2, 1)` is bounded by `L` times the two corrected periods it meets. -/
theorem abs_arm_le (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk) (g : ℤ → ℝ)
    (u v L E : ℝ) (huv : R.1.2 u ≤ R.1.2 v) (hlen : R.1.2 v - R.1.2 u ≤ L) (hL1 : L ≤ 1)
    (hlo : -2 ≤ R.1.2 u) (hhi : R.1.2 u < 1)
    (hE : ∀ k : ℤ, -2 ≤ k → k ≤ 0 →
      |P2.correctedPeriod h ω R g k| + |P2.correctedPeriod h ω R g (k + 1)| ≤ E) :
    |correctedOccurrenceCost h ω R g u v| ≤ L * E := by
  have hw := P2.abs_corrected_short_window_le h ω R g u v huv (hlen.trans hL1)
  have hfl := floor_bounds_of_mem hlo hhi
  have hk := hE ⌊R.1.2 u⌋ hfl.1 hfl.2
  have hnn : 0 ≤ |P2.correctedPeriod h ω R g ⌊R.1.2 u⌋| +
      |P2.correctedPeriod h ω R g (⌊R.1.2 u⌋ + 1)| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE0 : 0 ≤ E := hnn.trans hk
  calc
    |correctedOccurrenceCost h ω R g u v| ≤ _ := by
      simpa only [correctedOccurrenceCost] using hw
    _ ≤ L * (|P2.correctedPeriod h ω R g ⌊R.1.2 u⌋| +
        |P2.correctedPeriod h ω R g (⌊R.1.2 u⌋ + 1)|) :=
      mul_le_mul_of_nonneg_right hlen hnn
    _ ≤ L * E := mul_le_mul_of_nonneg_left hk ((sub_nonneg.mpr huv).trans hlen)

end AhlbergHoffman.Strict.R415.Recipes.Primary
