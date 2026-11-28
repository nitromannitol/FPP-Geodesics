/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RecordWalk
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! # Physical vertices in a closed nominal window

A corner meeting inside a window is
among its finite record vertices. Conversely every record vertex has an
occurrence between the two rounded cuts.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem mem_windowWalk_support_iff (R : ParametrizedWalk) {l r : ℝ} (hlr : l ≤ r)
    (v : ℤ × ℤ) :
    v ∈ (windowWalk R l r).support ↔
      ∃ i : ℤ, ⌊l⌋ ≤ i ∧ i ≤ ⌈r⌉ ∧ R.1.1 i = v := by
  have hfc : ⌊l⌋ ≤ ⌈r⌉ := (Int.floor_mono hlr).trans (Int.floor_le_ceil r)
  have hN : ((⌈r⌉ - ⌊l⌋).toNat : ℤ) = ⌈r⌉ - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨j, hj, hjm⟩
    change j ≤ (occurrenceWalk R ⌊l⌋ (⌈r⌉ - ⌊l⌋).toNat).length at hjm
    rw [occurrenceWalk_length] at hjm
    refine ⟨⌊l⌋ + j, by omega, by omega, ?_⟩
    exact (occurrenceWalk_getVert R ⌊l⌋ _ j hjm).symm.trans hj
  · rintro ⟨i, hi0, hi1, hiv⟩
    have hj : ((i - ⌊l⌋).toNat : ℤ) = i - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
    have hjm : (i - ⌊l⌋).toNat ≤ (⌈r⌉ - ⌊l⌋).toNat := by omega
    refine ⟨(i - ⌊l⌋).toNat, ?_, ?_⟩
    · change (occurrenceWalk R _ _).getVert _ = v
      rw [occurrenceWalk_getVert R ⌊l⌋ _ _ hjm, hj,
        show ⌊l⌋ + (i - ⌊l⌋) = i by omega, hiv]
    · simpa only [windowWalk, occurrenceWalk_length] using hjm

theorem mem_recordWalk_support_of_clock (R : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b)
    (i : ℤ) (hi : a ≤ R.1.2 i ∧ R.1.2 i ≤ b) :
    R.1.1 i ∈ (recordWalk R a b).walk.support := by
  apply (mem_windowWalk_support_iff R (cutParameter_le_lastParameter R hab) _).mpr
  refine ⟨i, ?_, ?_, rfl⟩
  · exact_mod_cast (Int.floor_le (cutParameter R a)).trans
      ((cutParameter_le_iff R a i).mpr hi.1)
  · exact_mod_cast ((le_lastParameter_iff R b i).mpr hi.2).trans
      (Int.le_ceil (lastParameter R b))

end AhlbergHoffman.Strict.Roads
