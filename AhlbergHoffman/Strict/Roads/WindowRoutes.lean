/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.FiniteRoutes
public import AhlbergHoffman.Strict.Roads.WindowClock

/-! # Ordered side portions between the two corner windows

Clock tracking, rather than an
assumption of self-avoidance or strict clock monotonicity, puts the two
selected corners in forward order along a finite side walk.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem sideSegment_recordWalk_exists (R : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b)
    {i j : ℤ} (hij : i ≤ j) (hi : ⌊cutParameter R a⌋ ≤ i)
    (hj : j ≤ ⌈lastParameter R b⌉) :
    ∃ s : grid.Walk (R.1.1 i) (R.1.1 j),
      sideSegment (recordWalk R a b) (R.1.1 i) (R.1.1 j) = some s := by
  let l := ⌊cutParameter R a⌋
  let t := ⌈lastParameter R b⌉
  have hlt : l ≤ t := (Int.floor_mono (cutParameter_le_lastParameter R hab)).trans
    (Int.floor_le_ceil _)
  have hi' : l ≤ i := hi
  have hj' : j ≤ t := hj
  have hNi : ((i - l).toNat : ℤ) = i - l := Int.toNat_of_nonneg (by omega)
  have hNj : ((j - l).toNat : ℤ) = j - l := Int.toNat_of_nonneg (by omega)
  have hNt : ((t - l).toNat : ℤ) = t - l := Int.toNat_of_nonneg (by omega)
  have hjm : (j - l).toNat ≤ (t - l).toNat := by omega
  apply sideSegment_exists_of_ordered (recordWalk R a b)
    (i := (i-l).toNat) (j := (j-l).toNat) (by omega)
  · exact hjm.trans_eq (occurrenceWalk_length R l (t-l).toNat).symm
  · change (occurrenceWalk R l (t-l).toNat).getVert (i-l).toNat = R.1.1 i
    rw [occurrenceWalk_getVert R l _ _ (by omega), hNi,
      show l + (i-l) = i by omega]
  · change (occurrenceWalk R l (t-l).toNat).getVert (j-l).toNat = R.1.1 j
    rw [occurrenceWalk_getVert R l _ _ hjm, hNj,
      show l + (j-l) = j by omega]

theorem sideSegment_exists_between_windows (R : ParametrizedWalk)
    {δ a b c d lo hi : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hstep : ∀ i : ℤ, R.1.2 (i + 1) - R.1.2 i ≤ δ)
    (horder : b + δ < c - δ) (hlo : lo ≤ a) (hhi : d ≤ hi)
    {x y : ℤ × ℤ} (hx : x ∈ (recordWalk R a b).walk.support)
    (hy : y ∈ (recordWalk R c d).walk.support) :
    ∃ s : grid.Walk x y, sideSegment (recordWalk R lo hi) x y = some s := by
  obtain ⟨i, hi0, hi1, hix⟩ :=
    (mem_windowWalk_support_iff R (cutParameter_le_lastParameter R hab) x).mp hx
  obtain ⟨j, hj0, hj1, hjy⟩ :=
    (mem_windowWalk_support_iff R (cutParameter_le_lastParameter R hcd) y).mp hy
  have hci := (clock_bounds_of_rounded_cuts R hstep hi0 hi1).2
  have hcj := (clock_bounds_of_rounded_cuts R hstep hj0 hj1).1
  have hij : i ≤ j := by
    apply le_of_not_gt
    intro hji
    have hh := clock_monotone R (show (j : ℝ) ≤ i by exact_mod_cast hji.le)
    linarith only [hh, hci, hcj, horder]
  have hδ : 0 ≤ δ := (sub_nonneg.mpr
    (clock_monotone R (show (i : ℝ) ≤ (i : ℝ) + 1 by linarith))).trans (hstep i)
  have habig : lo ≤ hi := by linarith only [hlo, hab, horder, hcd, hhi, hδ]
  obtain ⟨s, hs⟩ := sideSegment_recordWalk_exists R habig hij
    ((Int.floor_mono (cutParameter_mono R hlo)).trans hi0)
    (hj1.trans (Int.ceil_mono (lastParameter_mono R hhi)))
  subst x
  subst y
  exact ⟨s, hs⟩

end AhlbergHoffman.Strict.Roads
