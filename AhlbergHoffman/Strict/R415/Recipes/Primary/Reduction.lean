/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Baseline
public import AhlbergHoffman.Strict.R415.Recipes.Primary.LinkMeasurable

/-! # Two real inequalities for the primary minimum

The improvement argument bounds the primary minimum `min(B, L)` with the gauge input and the
link input of the preceding parts of the proof. Two real inequalities are used:
`|min B L| ≤ |B| + max (-L) 0` (`abs_min_le`), and `max (-L) 0 ≤ U / β` when `-U ≤ L β`,
`0 ≤ U` and `0 < β` (`max_neg_le_of_lower`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

/-! ### Two real inequalities for the primary minimum -/

theorem abs_min_le (B L : ℝ) : |min B L| ≤ |B| + max (-L) 0 := by
  rcases le_total B L with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (le_max_right _ _)
  · rw [min_eq_right h]
    rcases le_total 0 L with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [le_abs_self B, le_max_right (-L) 0]
    · rw [abs_of_nonpos h0]
      linarith [abs_nonneg B, le_max_left (-L) 0]

theorem max_neg_le_of_lower {L U β : ℝ} (hβ : 0 < β) (hU : -U ≤ L * β) (hU0 : 0 ≤ U) :
    max (-L) 0 ≤ U / β := by
  apply max_le
  · rw [le_div_iff₀ hβ]
    linarith
  · exact div_nonneg hU0 hβ.le

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### Transition links and the remainder -/

/-! ### The inputs and the side conditions -/

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

/-! ### The baseline and the primary minimum -/

variable {I F}

/-! ### Failed transition tests (improvement:transitions:eq3) -/

/-! ### Assembly -/

end AhlbergHoffman.Strict.R415.Recipes.Primary
