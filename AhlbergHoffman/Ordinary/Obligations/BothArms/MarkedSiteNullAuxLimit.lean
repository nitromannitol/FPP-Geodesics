/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Helpers for the marked-origin null event: the abstract limit argument

Source: Part I, (12.4) and Sections 12 and 13 (the marking event is the same for all M;
let M → ∞).

* `ae_mem_succ_forall`: if almost surely each member of the family passes to its successor, then
  almost surely the member of index `0` lies in the member of every index;
* `measure_zero_le_of_ae_forall`: the member of index `0` has measure at most that of the member of every index;
* `measure_eq_zero_of_ofReal_mul_le`: an Archimedean step: if `ofReal (M δ) * P E ≤ ofReal C` for all `M`, with
  `δ > 0` and `C ≥ 0`, then `P E = 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MarkedSiteNullAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost surely, membership at level `0` propagates to every level, when it propagates one level at a time. -/
theorem ae_mem_succ_forall (P : Measure Ω) (E : ℕ → Set Ω)
    (hstep : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ E m → ω ∈ E (m + 1)) :
    ∀ᵐ ω ∂P, ω ∈ E 0 → ∀ M : ℕ, ω ∈ E M := by
  filter_upwards [hstep] with ω hω h0 M
  induction M with
  | zero => exact h0
  | succ M ih => exact hω M ih

/-- The level-`0` event has measure at most that of the level-`M` event, when level `0` is almost surely contained
in level `M`. -/
theorem measure_zero_le_of_ae_forall (P : Measure Ω) (E : ℕ → Set Ω)
    (hstep : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ E m → ω ∈ E (m + 1)) (M : ℕ) :
    P (E 0) ≤ P (E M) := by
  refine measure_mono_ae ?_
  filter_upwards [ae_mem_succ_forall P E hstep] with ω hω h0
  exact hω h0 M

/-- If `ofReal (M δ) * P E ≤ ofReal C` for every `M : ℕ`, with `δ > 0` and `C ≥ 0`, then `P E = 0`. -/
theorem measure_eq_zero_of_ofReal_mul_le (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) (δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hE : ∀ M : ℕ, ENNReal.ofReal ((M : ℝ) * δ) * P E ≤ ENNReal.ofReal C) :
    P E = 0 := by
  by_contra hne
  have hpos : 0 < (P E).toReal := ENNReal.toReal_pos hne (measure_ne_top P E)
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (δ * (P E).toReal))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE M)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hC] at h2
  have h3 : C < (M : ℝ) * (δ * (P E).toReal) := by
    rwa [div_lt_iff₀ (mul_pos hδ hpos)] at hM
  nlinarith

end AhlbergHoffman.Ordinary.MarkedSiteNullAux
