/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# Counterclockwise order is unchanged by coalescence

For sufficiently large boxes, the common tail start lies in the box. Any last
visit must therefore be at or after the start of the common tail, and the last
visit points of the two paths agree.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartA

theorem isLastVisit_coalesce_forward {g g' : ℕ → ℤ × ℤ} {i j n k : ℕ}
    (htail : ∀ m, g (i + m) = g' (j + m))
    (hanchor : max |(g i).1| |(g i).2| ≤ (n : ℤ)) (hk : IsLastVisit g n k) :
    ∃ l, IsLastVisit g' n l ∧ g k = g' l := by
  have hik : i ≤ k := by
    by_contra h
    exact (not_lt_of_ge hanchor) (hk.2 i (by omega))
  refine ⟨j + (k - i), ?_, ?_⟩
  · constructor
    · have he : g k = g' (j + (k - i)) := by
        simpa only [Nat.add_sub_of_le hik] using htail (k - i)
      rw [← he]
      exact hk.1
    · intro q hq
      have hjq : j ≤ q := by omega
      have hidx : k < i + (q - j) := by omega
      have he : g (i + (q - j)) = g' q := by
        simpa only [Nat.add_sub_of_le hjq] using htail (q - j)
      rw [← he]
      exact hk.2 (i + (q - j)) hidx
  · simpa only [Nat.add_sub_of_le hik] using htail (k - i)

theorem endsCCW_congr_coalesce_aux {g g' h k : ℕ → ℤ × ℤ}
    (hc : Coalesce g g') : EndsCCW g h k ↔ EndsCCW g' h k := by
  obtain ⟨i, j, htail⟩ := hc
  let R := max |(g i).1| |(g i).2|
  have hR : R ≤ (R.toNat : ℤ) := Int.self_le_toNat R
  have hlarge : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℤ) := by
    refine eventually_atTop.mpr ⟨R.toNat, fun n hn => ?_⟩
    exact hR.trans (Int.ofNat_le.mpr hn)
  constructor
  · intro hEnds
    filter_upwards [hEnds, hlarge] with n hEnds hn
    obtain ⟨a, b, c, ha, hb, hc, harg⟩ := hEnds
    obtain ⟨a', ha', hpoint⟩ := isLastVisit_coalesce_forward htail hn ha
    refine ⟨a', b, c, ha', hb, hc, ?_⟩
    rw [← hpoint]
    exact harg
  · intro hEnds
    filter_upwards [hEnds, hlarge] with n hEnds hn
    obtain ⟨a', b, c, ha', hb, hc, harg⟩ := hEnds
    have htail' : ∀ m, g' (j + m) = g (i + m) := fun m => (htail m).symm
    have hstart : g i = g' j := by simpa only [Nat.add_zero] using htail 0
    have hn' : max |(g' j).1| |(g' j).2| ≤ (n : ℤ) := by
      rw [← hstart]
      exact hn
    obtain ⟨a, ha, hpoint⟩ := isLastVisit_coalesce_forward htail' hn' ha'
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [← hpoint]
    exact harg

end AhlbergHoffman.A2.PartA
