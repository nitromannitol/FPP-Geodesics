/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.EntryLookup
import Mathlib.Tactic

/-! # Window records determine a parametrized walk

A window record lists the pieces of the walk in the window, each with its two vertices, its two
fractions and its clock, but not the absolute index of its first piece. The normalization of
`ParametrizedWalk` (`p.2 (-1) < 0 ≤ p.2 0`) pins that index: the piece with index `-1` is the unique
piece whose clock is negative at its start and nonnegative at its end. Hence two walks whose window
records have the same entries for every window are equal (`walk_eq_of_recordEntries`).
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.P1 AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordData

theorem segmentClock_apply (R : ParametrizedWalk) (u v : ℝ) (t : unitInterval) :
    segmentClock R u v t = R.1.2 (u + (t : ℝ) * (v - u)) := rfl

theorem default_not_adj : ¬ grid.Adj (default : RoadEntry).1.1 (default : RoadEntry).1.2 :=
  fun h => h.ne rfl

/-- A real entry of one record is a real entry of the other. -/
theorem lt_portionLength_of_entry {R R' : ParametrizedWalk} {a b : ℝ} (hab : a < b) {k : ℕ}
    (hk : k < portionLength (cutParameter R a) (lastParameter R b))
    (h : recordEntry (roadRecord R a b hab.le).2 k = recordEntry (roadRecord R' a b hab.le).2 k) :
    k < portionLength (cutParameter R' a) (lastParameter R' b) := by
  by_contra hk'
  rw [recordEntry_roadRecord R hab k hk] at h
  have hd : recordEntry (roadRecord R' a b hab.le).2 k = default := by
    unfold recordEntry
    rw [List.getElem?_eq_none (by rw [roadRecord_length R' hab]; omega)]
    rfl
  rw [hd] at h
  have hadj := R.2.1 (occurrenceIndex (R, cutParameter R a, lastParameter R b) k)
  have h1 := congrArg (fun e : RoadEntry => e.1.1) h
  have h2 := congrArg (fun e : RoadEntry => e.1.2) h
  simp only [occurrenceEntry] at h1 h2
  rw [h1, h2] at hadj
  exact default_not_adj hadj

/-- Equal entries of one window. -/
theorem occurrenceEntry_eq {R R' : ParametrizedWalk} {a b : ℝ} (hab : a < b) {k : ℕ}
    (hk : k < portionLength (cutParameter R a) (lastParameter R b))
    (h : recordEntry (roadRecord R a b hab.le).2 k = recordEntry (roadRecord R' a b hab.le).2 k) :
    occurrenceEntry (R, cutParameter R a, lastParameter R b) k =
      occurrenceEntry (R', cutParameter R' a, lastParameter R' b) k := by
  rw [← recordEntry_roadRecord R hab k hk,
    ← recordEntry_roadRecord R' hab k (lt_portionLength_of_entry hab hk h)]
  exact h

/-- In a window containing the normalization piece, both walks start at the same parameter. -/
theorem cutParameter_eq_of_entries {R R' : ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (hl : cutParameter R a ≤ -1) (hr : 0 ≤ lastParameter R b)
    (h : ∀ k : ℕ, recordEntry (roadRecord R a b hab.le).2 k =
      recordEntry (roadRecord R' a b hab.le).2 k) :
    cutParameter R' a = cutParameter R a := by
  set l := cutParameter R a
  set r := lastParameter R b
  set l' := cutParameter R' a
  set r' := lastParameter R' b
  have hlr : l < r := cutParameter_lt_lastParameter R hab
  have hN : (portionLength l r : ℤ) = ⌈r⌉ - ⌊l⌋ := portionLength_cast hlr
  have hfl : ⌊l⌋ ≤ -1 := Int.floor_le_neg_one_iff.mpr (by linarith)
  have hcr : 0 ≤ ⌈r⌉ := Int.ceil_nonneg hr
  -- the normalization piece
  set k₀ : ℕ := (-1 - ⌊l⌋).toNat with hk₀
  have hk₀z : (k₀ : ℤ) = -1 - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
  have hk₀N : k₀ < portionLength l r := by
    have : (k₀ : ℤ) < portionLength l r := by rw [hN, hk₀z]; omega
    exact_mod_cast this
  have he := occurrenceEntry_eq hab hk₀N (h k₀)
  have hidx : occurrenceIndex (R, l, r) k₀ = -1 := by
    simp only [occurrenceIndex, hk₀z]; ring
  have hL : occurrenceLeft (R, l, r) k₀ = -1 := by
    simp only [occurrenceLeft, hidx]; push_cast; exact max_eq_right hl
  have hR : occurrenceRight (R, l, r) k₀ = 0 := by
    simp only [occurrenceRight, hidx]; push_cast; norm_num; exact hr
  -- clock values of the normalization piece
  have hc := congrArg (fun e : RoadEntry => e.2.2) he
  simp only [occurrenceEntry] at hc
  have hc0 := congrArg (fun f : C(unitInterval, ℝ) => f 0) hc
  have hc1 := congrArg (fun f : C(unitInterval, ℝ) => f 1) hc
  simp only [segmentClock_apply, Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at hc0 hc1
  rw [hL] at hc0
  rw [hR] at hc1
  have hneg : R.1.2 (-1) < 0 := R.2.2.2.2.2.2.1
  have hnn : 0 ≤ R.1.2 0 := R.2.2.2.2.2.2.2
  have hneg' : R'.1.2 (-1) < 0 := R'.2.2.2.2.2.2.1
  have hnn' : 0 ≤ R'.1.2 0 := R'.2.2.2.2.2.2.2
  -- the matching piece of `R'` has index `-1`
  set i' := occurrenceIndex (R', l', r') k₀
  have hL' : (i' : ℝ) ≤ occurrenceLeft (R', l', r') k₀ := le_max_right _ _
  have hR' : occurrenceRight (R', l', r') k₀ ≤ (i' : ℝ) + 1 := min_le_right _ _
  have hi' : i' = -1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i' : ℝ) + 1 ≤ -1 := by
        have : i' + 1 ≤ -1 := by omega
        exact_mod_cast this
      have := clock_monotone R' (hR'.trans hle)
      linarith
    · have hle : (0 : ℝ) ≤ i' := by
        have : 0 ≤ i' := by omega
        exact_mod_cast this
      have := clock_monotone R' (hle.trans hL')
      linarith
  have hfl' : ⌊l'⌋ = ⌊l⌋ := by
    have : ⌊l'⌋ + (k₀ : ℤ) = -1 := hi'
    omega
  -- equal first fractions
  have h0N : 0 < portionLength l r := lt_of_le_of_lt (Nat.zero_le _) hk₀N
  have he0 := occurrenceEntry_eq hab h0N (h 0)
  have hf := congrArg (fun e : RoadEntry => e.2.1.1) he0
  simp only [occurrenceEntry, occurrenceLeft, occurrenceIndex, Nat.cast_zero, add_zero] at hf
  rw [max_eq_left (Int.floor_le l), max_eq_left (Int.floor_le l')] at hf
  rw [hfl'] at hf
  linarith

/-- In such a window the entries of the two walks agree with the same pieces. -/
theorem vertex_clock_eq_of_entries {R R' : ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (hl : cutParameter R a ≤ -1) (hr : 0 ≤ lastParameter R b)
    (h : ∀ k : ℕ, recordEntry (roadRecord R a b hab.le).2 k =
      recordEntry (roadRecord R' a b hab.le).2 k)
    (i : ℤ) (hli : cutParameter R a ≤ i) (hir : (i : ℝ) + 1 ≤ lastParameter R b) :
    R'.1.1 i = R.1.1 i ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → R'.1.2 (i + t) = R.1.2 (i + t) := by
  set l := cutParameter R a
  set r := lastParameter R b
  have hll := cutParameter_eq_of_entries hab hl hr h
  have hlr : l < r := cutParameter_lt_lastParameter R hab
  have hN : (portionLength l r : ℤ) = ⌈r⌉ - ⌊l⌋ := portionLength_cast hlr
  have hfi : ⌊l⌋ ≤ i := (Int.floor_mono hli).trans_eq (Int.floor_intCast i)
  set k : ℕ := (i - ⌊l⌋).toNat with hk
  have hkz : (k : ℤ) = i - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
  have hir' : i < ⌈r⌉ := by
    have : (i : ℝ) < r := by linarith
    exact Int.lt_ceil.mpr this
  have hkN : k < portionLength l r := by
    have : (k : ℤ) < portionLength l r := by rw [hN, hkz]; omega
    exact_mod_cast this
  have he := occurrenceEntry_eq hab hkN (h k)
  rw [show cutParameter R' a = l from hll] at he
  have hidx : occurrenceIndex (R, l, r) k = i := by simp only [occurrenceIndex, hkz]; ring
  have hidx' : occurrenceIndex (R', l, lastParameter R' b) k = i := by
    simp only [occurrenceIndex, hkz]; ring
  have hL : occurrenceLeft (R, l, r) k = i := by
    simp only [occurrenceLeft, hidx]; exact max_eq_right hli
  have hR : occurrenceRight (R, l, r) k = i + 1 := by
    simp only [occurrenceRight, hidx]; exact min_eq_right hir
  have hv := congrArg (fun e : RoadEntry => e.1.1) he
  simp only [occurrenceEntry] at hv
  rw [hidx, hidx'] at hv
  refine ⟨hv.symm, fun t ht0 ht1 => ?_⟩
  have hfr := congrArg (fun e : RoadEntry => e.2.1) he
  simp only [occurrenceEntry, Prod.mk.injEq] at hfr
  rw [hL, hR, hidx, hidx'] at hfr
  have hL' : occurrenceLeft (R', l, lastParameter R' b) k = i := by linarith [hfr.1]
  have hR' : occurrenceRight (R', l, lastParameter R' b) k = i + 1 := by linarith [hfr.2]
  have hc := congrArg (fun e : RoadEntry => e.2.2) he
  simp only [occurrenceEntry] at hc
  rw [hL, hR, hL', hR'] at hc
  have hct := congrArg (fun f : C(unitInterval, ℝ) => f ⟨t, ht0, ht1⟩) hc
  simp only [segmentClock_apply, add_sub_cancel_left, mul_one] at hct
  exact hct.symm

/-- **Window records determine the walk.** -/
theorem walk_eq_of_recordEntries {R R' : ParametrizedWalk}
    (h : ∀ (a b : ℝ) (hab : a < b) (k : ℕ),
      recordEntry (roadRecord R a b hab.le).2 k = recordEntry (roadRecord R' a b hab.le).2 k) :
    R = R' := by
  have hpt (i : ℤ) : R'.1.1 i = R.1.1 i ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → R'.1.2 (i + t) = R.1.2 (i + t) := by
    set a := min (R.1.2 (-1)) (R.1.2 i) - 1
    set b := max (R.1.2 0) (R.1.2 (i + 1)) + 1
    have hneg : R.1.2 (-1) < 0 := R.2.2.2.2.2.2.1
    have hnn : 0 ≤ R.1.2 0 := R.2.2.2.2.2.2.2
    have hab : a < b := by
      have h1 := min_le_left (R.1.2 (-1)) (R.1.2 i)
      have h2 := le_max_left (R.1.2 0) (R.1.2 (i + 1))
      linarith
    have hl : cutParameter R a ≤ -1 :=
      (cutParameter_le_iff R a _).mpr (by have := min_le_left (R.1.2 (-1)) (R.1.2 i); linarith)
    have hli : cutParameter R a ≤ i :=
      (cutParameter_le_iff R a _).mpr (by have := min_le_right (R.1.2 (-1)) (R.1.2 i); linarith)
    have hr : 0 ≤ lastParameter R b :=
      (le_lastParameter_iff R b _).mpr (by have := le_max_left (R.1.2 0) (R.1.2 (i + 1)); linarith)
    have hir : (i : ℝ) + 1 ≤ lastParameter R b :=
      (le_lastParameter_iff R b _).mpr (by
        have := le_max_right (R.1.2 0) (R.1.2 (i + 1))
        linarith)
    exact vertex_clock_eq_of_entries hab hl hr (h a b hab) i hli hir
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact ((hpt i).1).symm
  · ext u
    have h := (hpt ⌊u⌋).2 (u - ⌊u⌋) (Int.fract_nonneg u) (Int.fract_lt_one u).le
    simp only [add_sub_cancel] at h
    exact h.symm

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
