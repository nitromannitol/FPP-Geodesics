/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.WalkPieces
public import Mathlib.Data.Int.Interval

/-!
# The finite menu of full-portion displacements

The integer `ℓ∞` sphere has `8r` points for every positive integer `r`.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Rate

def displacementBox (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) r) ×ˢ (Finset.Icc (-(r : ℤ)) r)

theorem mem_displacementBox_iff (r : ℕ) (z : ℤ × ℤ) :
    z ∈ displacementBox r ↔ latticeLinf z ≤ r := by
  simp only [displacementBox, Finset.mem_product, Finset.mem_Icc, latticeLinf, max_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · have hh : (z.1.natAbs : ℤ) ≤ r := by rw [Int.natCast_natAbs]; exact abs_le.2 h0
      exact_mod_cast hh
    · have hh : (z.2.natAbs : ℤ) ≤ r := by rw [Int.natCast_natAbs]; exact abs_le.2 h1
      exact_mod_cast hh
  · rintro ⟨h0, h1⟩
    have hh0 : (z.1.natAbs : ℤ) ≤ r := by exact_mod_cast h0
    have hh1 : (z.2.natAbs : ℤ) ≤ r := by exact_mod_cast h1
    rw [Int.natCast_natAbs] at hh0 hh1
    exact ⟨abs_le.1 hh0, abs_le.1 hh1⟩

theorem card_displacementBox (r : ℕ) : (displacementBox r).card = (2 * r + 1) ^ 2 := by
  simp only [displacementBox, Finset.card_product, Int.card_Icc]
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h, pow_two]

def displacementSphere (r : ℕ) : Finset (ℤ × ℤ) := displacementBox r \ displacementBox (r - 1)

theorem mem_displacementSphere_iff {r : ℕ} (hr : 0 < r) (z : ℤ × ℤ) :
    z ∈ displacementSphere r ↔ latticeLinf z = r := by
  simp only [displacementSphere, Finset.mem_sdiff, mem_displacementBox_iff]
  omega

theorem card_displacementSphere {r : ℕ} (hr : 0 < r) : (displacementSphere r).card = 8 * r := by
  have hsub : displacementBox (r - 1) ⊆ displacementBox r := by
    intro z hz
    rw [mem_displacementBox_iff] at hz ⊢
    omega
  have h := Finset.card_sdiff_add_card_eq_card hsub
  change (displacementSphere r).card + (displacementBox (r - 1)).card =
    (displacementBox r).card at h
  rw [card_displacementBox, card_displacementBox] at h
  have hcast : ((displacementSphere r).card : ℤ) + (2 * ((r - 1 : ℕ) : ℤ) + 1) ^ 2 =
      (2 * (r : ℤ) + 1) ^ 2 := by exact_mod_cast h
  have hrsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hrsub] at hcast
  have heq : ((displacementSphere r).card : ℤ) = 8 * (r : ℤ) := by nlinarith only [hcast]
  exact_mod_cast heq

theorem latticeL1_mem_displacementSphere {r : ℕ} (hr : 0 < r) {z : ℤ × ℤ}
    (hz : z ∈ displacementSphere r) : (r : ℝ) ≤ latticeL1 z ∧ latticeL1 z ≤ 2 * r := by
  have heq := (mem_displacementSphere_iff hr z).1 hz
  exact ⟨by simpa only [heq] using latticeLinf_le_latticeL1 z,
    by simpa only [heq] using latticeL1_le_two_latticeLinf z⟩

end AhlbergHoffman.Strict.Rate
