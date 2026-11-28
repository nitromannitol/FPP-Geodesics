/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar

/-!
# Preserving circular order by preserving branching prefixes
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

open Planar

theorem treeLike_of_prefix_or_avoid {a b f : ℕ → ℤ × ℤ}
    (hab : TreeLike a b)
    (hf : ∀ i, (∀ k ≤ i, f k = a k) ∨ ∀ j, f i ≠ b j) :
    TreeLike f b := by
  intro i j hij
  rcases hf i with hpre | hoff
  · obtain ⟨he, hagr⟩ := hab i j ((hpre i le_rfl).symm.trans hij)
    exact ⟨he, fun k hk => (hpre k hk).trans (hagr k hk)⟩
  · exact (hoff j hij).elim

theorem rayCode_lt_iff_of_prefix {a b f h : ℕ → ℤ × ℤ}
    (ha : ∀ n, squareLattice.Adj (a n) (a (n + 1)))
    (hb : ∀ n, squareLattice.Adj (b n) (b (n + 1)))
    (h0 : a 0 = b 0) (hne : a ≠ b) {M : ℕ}
    (hM : splitIndex a b < M)
    (hf : ∀ i ≤ M, f i = a i) (hh : ∀ i ≤ M, h i = b i) :
    rayCode f < rayCode h ↔ rayCode a < rayCode b := by
  obtain ⟨hpre, hsplit⟩ := splitIndex_spec h0 hne
  have hd := turnDigit_ne_of ha hb hpre hsplit
  have he : ∀ i < splitIndex a b, turnDigit a i = turnDigit b i :=
    fun i hi => turnDigit_eq_of_agree hpre hi
  have hdf : ∀ i ≤ splitIndex a b, turnDigit f i = turnDigit a i :=
    fun i hi => turnDigit_eq_of_agree hf (hi.trans_lt hM)
  have hdh : ∀ i ≤ splitIndex a b, turnDigit h i = turnDigit b i :=
    fun i hi => turnDigit_eq_of_agree hh (hi.trans_lt hM)
  have hef : ∀ i < splitIndex a b, turnDigit f i = turnDigit h i := by
    intro i hi
    rw [hdf i hi.le, hdh i hi.le, he i hi]
  have hne' : turnDigit f (splitIndex a b) ≠ turnDigit h (splitIndex a b) := by
    rwa [hdf _ le_rfl, hdh _ le_rfl]
  rw [rayCode_lt_iff_of_split hef hne', rayCode_lt_iff_of_split he hd,
    hdf _ le_rfl, hdh _ le_rfl]

theorem treeSBtw_iff_of_prefix {a b c f g h : ℕ → ℤ × ℤ}
    (ha : ∀ n, squareLattice.Adj (a n) (a (n + 1)))
    (hb : ∀ n, squareLattice.Adj (b n) (b (n + 1)))
    (hc : ∀ n, squareLattice.Adj (c n) (c (n + 1)))
    (hab0 : a 0 = b 0) (hbc0 : b 0 = c 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {M : ℕ}
    (hMab : splitIndex a b < M)
    (hMbc : splitIndex b c < M)
    (hMca : splitIndex c a < M)
    (hf : ∀ i ≤ M, f i = a i) (hg : ∀ i ≤ M, g i = b i)
    (hh : ∀ i ≤ M, h i = c i) :
    TreeSBtw f g h ↔ TreeSBtw a b c := by
  simp only [TreeSBtw,
    rayCode_lt_iff_of_prefix ha hb hab0 hab hMab hf hg,
    rayCode_lt_iff_of_prefix hb hc hbc0 hbc hMbc hg hh,
    rayCode_lt_iff_of_prefix hc ha (hab0.trans hbc0).symm hca hMca hh hf]

end AhlbergHoffman.A2.PartA
