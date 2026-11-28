/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.RebaseRecord
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Road records are determined by local agreement

The `roadRecord R a b` (both endpoint positions, every fractional edge
occurrence with its endpoint fractions and the whole nominal map) depends only on the
clock on an inspected occurrence window `[L, H]` and the vertices with labels
`⌊L⌋, …, ⌊H⌋ + 1`, provided the window has strict nominal margins
`clock L < a ≤ b < clock H`, also when the
two roads use different integer occurrence origins (`roadRecord_eq_of_local_rebase`).
First/last-cut pauses, both physical endpoints and the full fractional entry list are
retained. These are the deterministic inputs of the `RoadWithInputRadius.locality`
field.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### The finite occurrence list of a portion -/

/-- The number of candidate edge occurrences of the portion `[l, r]`. -/
def portionLength (l r : ℝ) : ℕ := (⌈r⌉ - ⌊l⌋).toNat

theorem occurrenceRecord_singleton_list (R : ParametrizedWalk) (l : ℝ) :
    (P1.occurrenceRecord R l l).2 = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro k hk
  have hn : ¬ P1.occurrenceLeft (R, l, l) k < P1.occurrenceRight (R, l, l) k :=
    not_lt_of_ge ((min_le_left _ _).trans (le_max_left _ _))
  simp only [P1.occurrenceOption, hn, ite_false]

theorem portionLength_cast {l r : ℝ} (h : l < r) :
    (portionLength l r : ℤ) = ⌈r⌉ - ⌊l⌋ :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_lt_ceil_of_lt h).le)

theorem occurrence_positive (R : ParametrizedWalk) {l r : ℝ} (h : l < r)
    (k : ℕ) (hk : k < portionLength l r) :
    P1.occurrenceLeft (R, l, r) k < P1.occurrenceRight (R, l, r) k := by
  have hi : ⌊l⌋ + (k : ℤ) < ⌈r⌉ := by
    have hk' : (k : ℤ) < portionLength l r := by exact_mod_cast hk
    rw [portionLength_cast h] at hk'
    omega
  have hir : (⌊l⌋ + (k : ℤ) : ℤ) < r := Int.lt_ceil.mp hi
  have hli : l < (⌊l⌋ : ℝ) + k + 1 :=
    (Int.lt_floor_add_one l).trans_le (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  simp only [P1.occurrenceLeft, P1.occurrenceRight, P1.occurrenceIndex, Int.cast_add,
    Int.cast_natCast]
  exact max_lt (lt_min h hli)
    (lt_min (by simpa only [Int.cast_add, Int.cast_natCast] using hir) (by linarith))

theorem occurrenceOption_terminal (R : ParametrizedWalk) {l r : ℝ} (h : l < r) :
    P1.occurrenceOption (R, l, r) (portionLength l r) = none := by
  have hi : P1.occurrenceIndex (R, l, r) (portionLength l r) = ⌈r⌉ := by
    dsimp only [P1.occurrenceIndex]
    rw [portionLength_cast h]
    omega
  have hbad : ¬ P1.occurrenceLeft (R, l, r) (portionLength l r) <
      P1.occurrenceRight (R, l, r) (portionLength l r) := by
    have hc := Int.le_ceil r
    dsimp only [P1.occurrenceLeft, P1.occurrenceRight]
    rw [hi]
    exact not_lt_of_ge ((min_le_left _ _).trans (hc.trans (le_max_right _ _)))
  simp only [P1.occurrenceOption, hbad, ite_false]

/-- Each positive occurrence appears once and in its original order. -/
theorem occurrenceRecord_list (R : ParametrizedWalk) {l r : ℝ} (h : l < r) :
    (P1.occurrenceRecord R l r).2 =
      (List.range (portionLength l r)).map (P1.occurrenceEntry (R, l, r)) := by
  change (List.range (portionLength l r + 1)).filterMap _ = _
  rw [List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, occurrenceOption_terminal R h,
    List.append_nil]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro k hk
  simp only [P1.occurrenceOption, occurrence_positive R h k (List.mem_range.mp hk), ite_true]

/-! ### Record compatibility needs identities only on the inspected portion -/

theorem translateEntry_zero_zero (e : P1.RoadEntry) : P1.translateEntry 0 0 e = e := by
  simp [P1.translateEntry]

theorem occurrenceEntry_local_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (l r : ℝ) (hlr : l < r)
    (hv : ∀ i : ℤ, ⌊l⌋ ≤ i → i ≤ ⌈r⌉ → R.1.1 (i + k) = S.1.1 i + z)
    (hc : ∀ u : ℝ, l ≤ u → u ≤ r → R.1.2 (u + k) = S.1.2 u + c)
    (j : ℕ) (hj : j < portionLength l r) :
    P1.occurrenceEntry (R, l + k, r + k) j =
      P1.translateEntry z c (P1.occurrenceEntry (S, l, r) j) := by
  have hlen := portionLength_cast hlr
  have hjZ : (j : ℤ) < portionLength l r := by exact_mod_cast hj
  have hi₀ : ⌊l⌋ ≤ P1.occurrenceIndex (S, l, r) j := by
    dsimp only [P1.occurrenceIndex]; omega
  have hi₁ : P1.occurrenceIndex (S, l, r) j + 1 ≤ ⌈r⌉ := by
    dsimp only [P1.occurrenceIndex]; omega
  have hpos := occurrence_positive S hlr j hj
  have hu : l ≤ P1.occurrenceLeft (S, l, r) j := le_max_left _ _
  have hv' : P1.occurrenceRight (S, l, r) j ≤ r := min_le_left _ _
  simp only [P1.occurrenceEntry, P1.occurrenceIndex_rebase R S, P1.occurrenceLeft_rebase R S,
    P1.occurrenceRight_rebase R S, P1.translateEntry]
  rw [hv _ hi₀ (by omega), show P1.occurrenceIndex (S, l, r) j + k + 1 =
      (P1.occurrenceIndex (S, l, r) j + 1) + k by omega, hv _ (by omega) hi₁]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [Int.cast_add, add_sub_add_right_eq_sub]
  apply ContinuousMap.ext
  intro t
  change R.1.2 (P1.occurrenceLeft (S, l, r) j + k + (t : ℝ) *
      (P1.occurrenceRight (S, l, r) j + k - (P1.occurrenceLeft (S, l, r) j + k))) =
    S.1.2 (P1.occurrenceLeft (S, l, r) j + (t : ℝ) *
      (P1.occurrenceRight (S, l, r) j - P1.occurrenceLeft (S, l, r) j)) + c
  rw [show P1.occurrenceLeft (S, l, r) j + k + (t : ℝ) *
      (P1.occurrenceRight (S, l, r) j + k - (P1.occurrenceLeft (S, l, r) j + k)) =
    (P1.occurrenceLeft (S, l, r) j + (t : ℝ) *
      (P1.occurrenceRight (S, l, r) j - P1.occurrenceLeft (S, l, r) j)) + k by ring]
  apply hc
  · exact hu.trans (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.mpr hpos.le)))
  · have ht := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hpos.le)
    linarith only [ht, hv']

/-- Literal finite-list compatibility under a rebase on the inspected portion only. -/
theorem occurrenceRecord_local_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (l r : ℝ) (hlr : l < r)
    (hv : ∀ i : ℤ, ⌊l⌋ ≤ i → i ≤ ⌈r⌉ → R.1.1 (i + k) = S.1.1 i + z)
    (hc : ∀ u : ℝ, l ≤ u → u ≤ r → R.1.2 (u + k) = S.1.2 u + c) :
    (P1.occurrenceRecord R (l + k) (r + k)).2 =
      (P1.occurrenceRecord S l r).2.map (P1.translateEntry z c) := by
  rw [occurrenceRecord_list R (show l + (k : ℝ) < r + k by linarith only [hlr]),
    occurrenceRecord_list S hlr]
  simp only [portionLength, Int.ceil_add_intCast, Int.floor_add_intCast,
    add_sub_add_right_eq_sub, List.map_map]
  apply List.map_congr_left
  intro j hj
  exact occurrenceEntry_local_rebase R S k z c l r hlr hv hc j (List.mem_range.mp hj)

theorem occurrenceRecord_local_rebase_le (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ) (c : ℝ)
    (l r : ℝ) (hlr : l ≤ r)
    (hv : ∀ i : ℤ, ⌊l⌋ ≤ i → i ≤ ⌈r⌉ → R.1.1 (i + k) = S.1.1 i + z)
    (hc : ∀ u : ℝ, l ≤ u → u ≤ r → R.1.2 (u + k) = S.1.2 u + c) :
    (P1.occurrenceRecord R (l + k) (r + k)).2 =
      (P1.occurrenceRecord S l r).2.map (P1.translateEntry z c) := by
  rcases eq_or_lt_of_le hlr with h | h
  · subst r
    rw [occurrenceRecord_singleton_list, occurrenceRecord_singleton_list, List.map_nil]
  exact occurrenceRecord_local_rebase R S k z c l r h hv hc

/-! ### Cuts are determined by the clock on a window with strict margins -/

theorem cutParameter_mem_local (R : ParametrizedWalk) {L H t : ℝ}
    (hL : R.1.2 L < t) (hH : t ≤ R.1.2 H) : cutParameter R t ∈ Icc L H :=
  ⟨((P1.lt_cutParameter_iff R t L).mpr hL).le, (P1.cutParameter_le_iff R t H).mpr hH⟩

theorem lastParameter_mem_local (R : ParametrizedWalk) {L H t : ℝ}
    (hL : R.1.2 L ≤ t) (hH : t < R.1.2 H) : P1.lastParameter R t ∈ Icc L H :=
  ⟨(P1.le_lastParameter_iff R t L).mpr hL, ((P1.lastParameter_lt_iff R t H).mpr hH).le⟩

/-! ### The same with a different integer occurrence origin -/

theorem cutParameter_eq_of_local_rebase (R S : ParametrizedWalk) (k : ℤ) {L H t : ℝ}
    (hLH : L ≤ H) (hc : ∀ u ∈ Icc L H, R.1.2 (u + k) = S.1.2 u)
    (hL : S.1.2 L < t) (hH : t < S.1.2 H) :
    cutParameter R t = cutParameter S t + k := by
  have hRL : R.1.2 (L + k) < t := (hc L ⟨le_rfl, hLH⟩).trans_lt hL
  have hRH : t < R.1.2 (H + k) := hH.trans_eq (hc H ⟨hLH, le_rfl⟩).symm
  have hR := cutParameter_mem_local R hRL hRH.le
  have hS := cutParameter_mem_local S hL hH.le
  have hle : cutParameter R t ≤ cutParameter S t + k := by
    apply (P1.cutParameter_le_iff R t _).mpr
    rw [hc _ hS, P1.clock_cutParameter]
  have hge : cutParameter S t ≤ cutParameter R t - k := by
    apply (P1.cutParameter_le_iff S t _).mpr
    have he := hc (cutParameter R t - k) ⟨by linarith only [hR.1], by linarith only [hR.2]⟩
    rw [sub_add_cancel, P1.clock_cutParameter] at he
    exact he.le
  exact le_antisymm hle (by linarith only [hge])

theorem lastParameter_eq_of_local_rebase (R S : ParametrizedWalk) (k : ℤ) {L H t : ℝ}
    (hLH : L ≤ H) (hc : ∀ u ∈ Icc L H, R.1.2 (u + k) = S.1.2 u)
    (hL : S.1.2 L < t) (hH : t < S.1.2 H) :
    P1.lastParameter R t = P1.lastParameter S t + k := by
  have hRL : R.1.2 (L + k) < t := (hc L ⟨le_rfl, hLH⟩).trans_lt hL
  have hRH : t < R.1.2 (H + k) := hH.trans_eq (hc H ⟨hLH, le_rfl⟩).symm
  have hR := lastParameter_mem_local R hRL.le hRH
  have hS := lastParameter_mem_local S hL.le hH
  have hle : P1.lastParameter R t - k ≤ P1.lastParameter S t := by
    apply (P1.le_lastParameter_iff S t _).mpr
    have he := hc (P1.lastParameter R t - k) ⟨by linarith only [hR.1], by linarith only [hR.2]⟩
    rw [sub_add_cancel, P1.clock_lastParameter] at he
    exact he.ge
  have hge : P1.lastParameter S t + k ≤ P1.lastParameter R t := by
    apply (P1.le_lastParameter_iff R t _).mpr
    rw [hc _ hS, P1.clock_lastParameter]
  exact le_antisymm (by linarith only [hle]) hge

theorem walkPoint_eq_of_local_rebase (R S : ParametrizedWalk) (k : ℤ) {L H u : ℝ}
    (hv : ∀ i : ℤ, ⌊L⌋ ≤ i → i ≤ ⌊H⌋ + 1 → R.1.1 (i + k) = S.1.1 i)
    (hu : u ∈ Icc L H) : walkPoint R (u + k) = walkPoint S u := by
  have hlo := Int.floor_mono hu.1
  have hhi := Int.floor_mono hu.2
  rw [walkPoint, walkPoint, Int.floor_add_intCast,
    hv _ hlo (by omega), show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega,
    hv _ (by omega) (by omega)]
  simp only [Int.cast_add]
  congr 2 <;> ring

/-- Actual-cut locality allowing a different integer occurrence origin `k`: only the
finite inspected region must agree after rebasing. -/
theorem roadRecord_eq_of_local_rebase (R S : ParametrizedWalk) (k : ℤ) {L H a b : ℝ}
    (hLH : L ≤ H) (hab : a ≤ b)
    (hc : ∀ u ∈ Icc L H, R.1.2 (u + k) = S.1.2 u)
    (hv : ∀ i : ℤ, ⌊L⌋ ≤ i → i ≤ ⌊H⌋ + 1 → R.1.1 (i + k) = S.1.1 i)
    (hL : S.1.2 L < a) (hH : b < S.1.2 H) : roadRecord R a b hab = roadRecord S a b hab := by
  have hl := cutParameter_eq_of_local_rebase R S k hLH hc hL (hab.trans_lt hH)
  have hr := lastParameter_eq_of_local_rebase R S k hLH hc (hL.trans_le hab) hH
  have hcut := cutParameter_mem_local S hL (hab.trans hH.le)
  have hlast := lastParameter_mem_local S (hL.le.trans hab) hH
  rw [P1.roadRecord_eq_occurrenceRecord, P1.roadRecord_eq_occurrenceRecord, hl, hr]
  apply Prod.ext
  · exact Prod.ext (walkPoint_eq_of_local_rebase R S k hv hcut)
      (walkPoint_eq_of_local_rebase R S k hv hlast)
  · have hh := occurrenceRecord_local_rebase_le R S k 0 0
        (cutParameter S a) (P1.lastParameter S b) (P1.cutParameter_le_lastParameter S hab)
        (fun i hi hi' => by
          rw [add_zero]
          exact hv i ((Int.floor_mono hcut.1).trans hi)
            (hi'.trans ((Int.ceil_mono hlast.2).trans (Int.ceil_le_floor_add_one H))))
        (fun u hu hu' => by
          rw [add_zero]
          exact hc u ⟨hcut.1.trans hu, hu'.trans hlast.2⟩)
    have hid : P1.translateEntry 0 0 = id := funext translateEntry_zero_zero
    simpa only [hid, List.map_id] using hh

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
