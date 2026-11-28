/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_Portion

/-! # Recovering interior vertex occurrences from the local record

Equality of
records identifies interior occurrences in order, without revealing an
absolute integer origin. Repeated visits remain separate occurrences.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.P1

theorem interior_occurrence_index (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (i : ℤ) (hai : a < R.1.2 i) (hib : R.1.2 i < b) :
    ∃ k : ℕ, k < portionLength (cutParameter R a) (lastParameter R b) ∧
      occurrenceIndex (R,cutParameter R a,lastParameter R b) k = i ∧
      occurrenceLeft (R,cutParameter R a,lastParameter R b) k = i := by
  have hli : cutParameter R a < (i : ℝ) := by
    by_contra h
    have := clock_monotone R (le_of_not_gt h)
    rw [clock_cutParameter] at this
    exact hai.not_ge this
  have hir : (i : ℝ) < lastParameter R b := by
    by_contra h
    have := clock_monotone R (le_of_not_gt h)
    rw [clock_lastParameter] at this
    exact hib.not_ge this
  have hfloor : ⌊cutParameter R a⌋ ≤ i :=
    Int.cast_le.mp ((Int.floor_le _).trans hli.le)
  have hceil : i < ⌈lastParameter R b⌉ := Int.lt_ceil.mpr hir
  let k := (i - ⌊cutParameter R a⌋).toNat
  have hk : (k : ℤ) = i - ⌊cutParameter R a⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr hfloor)
  refine ⟨k, ?_, ?_, ?_⟩
  · apply Int.ofNat_lt.mp
    rw [portionLength_cast (cutParameter_lt_lastParameter R hab), hk]
    omega
  · dsimp only [occurrenceIndex]
    omega
  · dsimp only [occurrenceLeft, occurrenceIndex]
    rw [show ⌊cutParameter R a⌋ + (k : ℤ) = i by omega]
    exact max_eq_right hli.le

/-- Reading a complete occurrence at fraction zero recovers its actual clock value. -/
theorem occurrenceEntry_start (R : ParametrizedWalk) (l r : ℝ) (k : ℕ)
    (hzero : (occurrenceEntry (R,l,r) k).2.1.1 = 0) :
    (occurrenceEntry (R,l,r) k).2.2 0 = R.1.2 (occurrenceIndex (R,l,r) k) := by
  have hu : occurrenceLeft (R,l,r) k = occurrenceIndex (R,l,r) k :=
    sub_eq_zero.mp hzero
  simp only [occurrenceEntry, segmentClock, ContinuousMap.coe_mk, show ((0 : unitInterval) : ℝ) = 0 from rfl,
    zero_mul, add_zero, hu]

end AhlbergHoffman.Strict.R415.P1
