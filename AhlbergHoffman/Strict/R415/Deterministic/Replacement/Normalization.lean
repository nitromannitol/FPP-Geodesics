/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.Cuts
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! # First-cut normalization of a concatenated walk

After a physical splice the concatenated vertex sequence has the actual adjacency and a
continuous, monotone, proper clock; only the irrelevant global integer origin is
unnormalized. `normalizeWalk` shifts the integer labels so that the convention
`clock (-1) < 0 ≤ clock 0` of `ParametrizedWalk` holds; it changes neither vertices nor
clock values, only their labels (`normalizeWalk_vertex`, `normalizeWalk_clock`).
-/

@[expose] public noncomputable section

open Filter Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- Proper monotone clocks have only finitely many edge occurrences in every closed
window. -/
theorem finite_occurrences (f : C(ℝ, ℝ)) (hm : Monotone f)
    (hb : Tendsto f atBot atBot) (ht : Tendsto f atTop atTop) (a b : ℝ) :
    {i : ℤ | f i ≤ b ∧ a ≤ f (i + 1)}.Finite := by
  obtain ⟨l, hl⟩ := (hb.eventually (eventually_lt_atBot a)).exists
  obtain ⟨r, hr⟩ := (ht.eventually (eventually_gt_atTop b)).exists
  apply (Set.finite_Icc (⌊l⌋ : ℤ) ⌈r⌉).subset
  intro i hi
  have hli : l < (i : ℝ) + 1 := by
    by_contra h
    exact (hl.trans_le hi.2).not_ge (hm (le_of_not_gt h))
  have hir : (i : ℝ) < r := by
    by_contra h
    exact (hr.trans_le (hm (le_of_not_gt h))).not_ge hi.1
  have hlow : ⌊l⌋ < i + 1 := Int.floor_lt.mpr (by exact_mod_cast hli)
  have hhigh : i < ⌈r⌉ := Int.lt_ceil.mpr hir
  exact ⟨by omega, hhigh.le⟩

/-- An adjacent vertex sequence with a continuous, monotone, proper clock, before the
integer origin is normalized. -/
def UnnormalizedWalk :=
  {p : (ℤ → ℤ × ℤ) × C(ℝ, ℝ) //
    (∀ i : ℤ, grid.Adj (p.1 i) (p.1 (i + 1))) ∧ Monotone p.2 ∧
      Tendsto p.2 atBot atBot ∧ Tendsto p.2 atTop atTop}

/-- The first occurrence coordinate of nonnegative nominal level. -/
def normalizationCut (R : UnnormalizedWalk) : ℝ := sInf {u : ℝ | 0 ≤ R.1.2 u}

theorem normalization_upper_nonempty (R : UnnormalizedWalk) :
    {u : ℝ | 0 ≤ R.1.2 u}.Nonempty := by
  obtain ⟨u, hu⟩ := (R.2.2.2.2.eventually (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨u, hu⟩

theorem normalization_upper_bddBelow (R : UnnormalizedWalk) :
    BddBelow {u : ℝ | 0 ≤ R.1.2 u} := by
  obtain ⟨u, hu⟩ := (R.2.2.2.1.eventually (eventually_lt_atBot (0 : ℝ))).exists
  exact ⟨u, fun v hv => le_of_not_gt (fun hvu => (hu.trans_le' (R.2.2.1 hvu.le)).not_ge hv)⟩

theorem normalizationCut_mem (R : UnnormalizedWalk) : 0 ≤ R.1.2 (normalizationCut R) :=
  (isClosed_le continuous_const R.1.2.continuous).csInf_mem
    (normalization_upper_nonempty R) (normalization_upper_bddBelow R)

theorem normalizationCut_le_iff (R : UnnormalizedWalk) (u : ℝ) :
    normalizationCut R ≤ u ↔ 0 ≤ R.1.2 u :=
  ⟨fun h => (normalizationCut_mem R).trans (R.2.2.1 h),
    csInf_le (normalization_upper_bddBelow R)⟩

/-- The integer origin shift: the first vertex occurrence of nonnegative level. -/
def normalizationIndex (R : UnnormalizedWalk) : ℤ := ⌈normalizationCut R⌉

/-- The clock with integer labels shifted by `k`. -/
def normalizedClock (R : UnnormalizedWalk) (k : ℤ) : C(ℝ, ℝ) :=
  ⟨fun u => R.1.2 (u + k), R.1.2.continuous.comp (by fun_prop)⟩

theorem normalizedClock_monotone (R : UnnormalizedWalk) (k : ℤ) :
    Monotone (normalizedClock R k) := fun _ _ h => R.2.2.1 (add_le_add h le_rfl)

theorem normalizedClock_atTop (R : UnnormalizedWalk) (k : ℤ) :
    Tendsto (normalizedClock R k) atTop atTop := by
  apply ((normalizedClock_monotone R k).tendsto_atTop_atTop_iff).mpr
  intro b
  obtain ⟨u, hu⟩ := (R.2.2.2.2.eventually (eventually_ge_atTop b)).exists
  exact ⟨u - k, by simpa only [normalizedClock, ContinuousMap.coe_mk, sub_add_cancel] using hu⟩

theorem normalizedClock_atBot (R : UnnormalizedWalk) (k : ℤ) :
    Tendsto (normalizedClock R k) atBot atBot := by
  apply ((normalizedClock_monotone R k).tendsto_atBot_atBot_iff).mpr
  intro b
  obtain ⟨u, hu⟩ := (R.2.2.2.1.eventually (eventually_le_atBot b)).exists
  exact ⟨u - k, by simpa only [normalizedClock, ContinuousMap.coe_mk, sub_add_cancel] using hu⟩

/-- The normalized road: integer labels shifted to the first vertex occurrence of
nonnegative nominal level. -/
def normalizeWalk (R : UnnormalizedWalk) : ParametrizedWalk :=
  let k := normalizationIndex R
  ⟨((fun i => R.1.1 (i + k)), normalizedClock R k),
    (fun i => by simpa only [add_right_comm i 1 k] using R.2.1 (i + k)),
    normalizedClock_monotone R k, normalizedClock_atBot R k, normalizedClock_atTop R k,
    finite_occurrences _ (normalizedClock_monotone R k)
      (normalizedClock_atBot R k) (normalizedClock_atTop R k),
    (by
      have h : (-1 : ℝ) + (k : ℝ) < normalizationCut R := by
        have := Int.ceil_lt_add_one (normalizationCut R)
        dsimp only [k, normalizationIndex]
        linarith only [this]
      exact lt_of_not_ge (fun hz => h.not_ge ((normalizationCut_le_iff R _).mpr hz))),
    (by
      change 0 ≤ R.1.2 (0 + (k : ℝ))
      rw [zero_add]
      exact (normalizationCut_le_iff R _).mp (Int.le_ceil _))⟩

theorem normalizeWalk_vertex (R : UnnormalizedWalk) (i : ℤ) :
    (normalizeWalk R).1.1 i = R.1.1 (i + normalizationIndex R) := rfl

theorem normalizeWalk_clock (R : UnnormalizedWalk) (u : ℝ) :
    (normalizeWalk R).1.2 u = R.1.2 (u + normalizationIndex R) := rfl

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
