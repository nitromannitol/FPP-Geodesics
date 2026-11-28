/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Basic.ENNReal.Real

/-! # A finite family of probability errors with a common real bound -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measure_iUnion_fin_le_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) {δ : ℝ}
    (hA : ∀ i, P (A i) ≤ ENNReal.ofReal δ) :
    P (⋃ i, A i) ≤ ENNReal.ofReal ((n : ℝ) * δ) := by
  calc
    P (⋃ i, A i) ≤ ∑ i, P (A i) := measure_iUnion_fintype_le P A
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal δ := Finset.sum_le_sum fun i _ => hA i
    _ = ENNReal.ofReal ((n : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

end AhlbergHoffman.A2.PartC.Barrier
