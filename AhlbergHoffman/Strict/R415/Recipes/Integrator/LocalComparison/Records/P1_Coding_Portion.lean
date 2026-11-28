/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.RebaseRecord
import Mathlib.Data.List.Basic

/-! # Relative occurrence coordinates in a nondegenerate record

The record does not
contain the global integer origin. Its list positions are precisely the
relative occurrence indices, including every positive-length pause.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.P1

def portionLength (l r : ℝ) : ℕ := (⌈r⌉ - ⌊l⌋).toNat

theorem portionLength_cast {l r : ℝ} (h : l < r) :
    (portionLength l r : ℤ) = ⌈r⌉ - ⌊l⌋ :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_lt_ceil_of_lt h).le)

theorem occurrence_positive (R : ParametrizedWalk) {l r : ℝ} (h : l < r)
    (k : ℕ) (hk : k < portionLength l r) :
    occurrenceLeft (R,l,r) k < occurrenceRight (R,l,r) k := by
  have hi : ⌊l⌋ + (k : ℤ) < ⌈r⌉ := by
    have hk' : (k : ℤ) < portionLength l r := by exact_mod_cast hk
    rw [portionLength_cast h] at hk'
    omega
  have hir : (⌊l⌋ + (k : ℤ) : ℤ) < r := Int.lt_ceil.mp hi
  have hli : l < (⌊l⌋ : ℝ) + k + 1 :=
    (Int.lt_floor_add_one l).trans_le (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  simp only [occurrenceLeft, occurrenceRight, occurrenceIndex, Int.cast_add, Int.cast_natCast]
  exact max_lt (lt_min h hli) (lt_min (by simpa only [Int.cast_add, Int.cast_natCast] using hir)
    (by linarith))

theorem occurrenceOption_terminal (R : ParametrizedWalk) {l r : ℝ} (h : l < r) :
    occurrenceOption (R,l,r) (portionLength l r) = none := by
  have hi : occurrenceIndex (R,l,r) (portionLength l r) = ⌈r⌉ := by
    dsimp only [occurrenceIndex]
    rw [portionLength_cast h]
    omega
  have hbad : ¬ occurrenceLeft (R,l,r) (portionLength l r) <
      occurrenceRight (R,l,r) (portionLength l r) := by
    have hc := Int.le_ceil r
    dsimp only [occurrenceLeft, occurrenceRight]
    rw [hi]
    exact not_lt_of_ge ((min_le_left _ _).trans (hc.trans (le_max_right _ _)))
  simp only [occurrenceOption, hbad, ite_false]

/-- Each positive occurrence appears once and in its original order. -/
theorem occurrenceRecord_list (R : ParametrizedWalk) {l r : ℝ} (h : l < r) :
    (occurrenceRecord R l r).2 =
      (List.range (portionLength l r)).map (occurrenceEntry (R,l,r)) := by
  change (List.range (portionLength l r + 1)).filterMap _ = _
  rw [List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, occurrenceOption_terminal R h,
    List.append_nil]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro k hk
  simp only [occurrenceOption, occurrence_positive R h k (List.mem_range.mp hk), ite_true]

theorem occurrenceRecord_length (R : ParametrizedWalk) {l r : ℝ} (h : l < r) :
    (occurrenceRecord R l r).2.length = portionLength l r := by
  rw [occurrenceRecord_list R h, List.length_map, List.length_range]

theorem occurrenceRecord_getElem (R : ParametrizedWalk) {l r : ℝ} (h : l < r)
    (k : ℕ) (hk : k < portionLength l r) :
    (occurrenceRecord R l r).2[k]'(by rw [occurrenceRecord_length R h]; exact hk) =
      occurrenceEntry (R,l,r) k := by
  simp only [occurrenceRecord_list R h, List.getElem_map, List.getElem_range]

theorem cutParameter_lt_lastParameter (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    cutParameter R a < lastParameter R b := by
  by_contra h
  have hc := clock_monotone R (le_of_not_gt h)
  rw [clock_cutParameter, clock_lastParameter] at hc
  exact hab.not_ge hc

/-- This form exposes exactly the finite list consumed by local constructions. -/
theorem roadRecord_list (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) :
    (roadRecord R a b hab.le).2 =
      (List.range (portionLength (cutParameter R a) (lastParameter R b))).map
        (occurrenceEntry (R,cutParameter R a,lastParameter R b)) := by
  rw [roadRecord_eq_occurrenceRecord]
  exact occurrenceRecord_list R (cutParameter_lt_lastParameter R hab)

end AhlbergHoffman.Strict.R415.P1
