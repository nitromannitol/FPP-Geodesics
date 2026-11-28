/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.Infra.Planar.TreeOrder

/-! # Finite prefixes determine strict rooted circular comparisons -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

/-- Agreement past the first split preserves both strict comparisons of
the ray codes with a fixed ray. -/
theorem rayCode_comparisons_of_agreeUpTo {a k q : ℕ → ℤ × ℤ}
    (ha : ∀ n, squareLattice.Adj (a n) (a (n + 1)))
    (hk : ∀ n, squareLattice.Adj (k n) (k (n + 1)))
    (h0 : a 0 = k 0) (hne : a ≠ k)
    (hagree : AgreeUpTo q k (splitIndex a k + 1)) :
    (rayCode a < rayCode q ↔ rayCode a < rayCode k) ∧
      (rayCode q < rayCode a ↔ rayCode k < rayCode a) := by
  obtain ⟨hpre, hnext⟩ := splitIndex_spec h0 hne
  have hdigits : ∀ i < splitIndex a k, turnDigit a i = turnDigit k i :=
    fun i hi => turnDigit_eq_of_agree hpre hi
  have hdiff := turnDigit_ne_of ha hk hpre hnext
  have hqdigits : ∀ i ≤ splitIndex a k, turnDigit q i = turnDigit k i :=
    fun i hi => turnDigit_eq_of_agree hagree (by omega)
  have hpredigits : ∀ i < splitIndex a k, turnDigit a i = turnDigit q i :=
    fun i hi => (hdigits i hi).trans (hqdigits i hi.le).symm
  have hdiffq : turnDigit a (splitIndex a k) ≠ turnDigit q (splitIndex a k) := by
    rw [hqdigits _ le_rfl]
    exact hdiff
  constructor
  · rw [rayCode_lt_iff_of_split hpredigits hdiffq,
      rayCode_lt_iff_of_split hdigits hdiff, hqdigits _ le_rfl]
  · rw [rayCode_lt_iff_of_split (fun i hi => (hpredigits i hi).symm) hdiffq.symm,
      rayCode_lt_iff_of_split (fun i hi => (hdigits i hi).symm) hdiff.symm,
      hqdigits _ le_rfl]

/-- The strict circular comparison with two fixed boundary rays is constant
on a sufficiently long prefix neighborhood of a third, distinct ray. -/
theorem treeSBtw_iff_of_agreeUpTo {a h k q : ℕ → ℤ × ℤ}
    (ha : ∀ n, squareLattice.Adj (a n) (a (n + 1)))
    (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1)))
    (hk : ∀ n, squareLattice.Adj (k n) (k (n + 1)))
    (ha0 : a 0 = k 0) (hh0 : h 0 = k 0) (hak : a ≠ k) (hhk : h ≠ k)
    (hagree : AgreeUpTo q k (max (splitIndex a k) (splitIndex h k) + 1)) :
    TreeSBtw a q h ↔ TreeSBtw a k h := by
  have hqa := rayCode_comparisons_of_agreeUpTo ha hk ha0 hak
    (fun i hi => hagree i (by omega))
  have hqh := rayCode_comparisons_of_agreeUpTo hh hk hh0 hhk
    (fun i hi => hagree i (by omega))
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hqa.1.1 h1, hqh.2.1 h2⟩
    · exact Or.inr (Or.inl ⟨hqh.2.1 h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hqa.1.1 h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hqa.1.2 h1, hqh.2.2 h2⟩
    · exact Or.inr (Or.inl ⟨hqh.2.2 h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hqa.1.2 h2⟩)

end AhlbergHoffman.A2.PartB.Transfer
