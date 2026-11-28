/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.IdealAux.BracketLimit
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# The closed end interval in the cut order

For `E, A, B` in strict counterclockwise order, an end lies in the closed interval `[A, B]` of ends
(`EndsIcc A B g`) iff it lies between `A` and `B` in the order cut at `E` (`EndsLE E A g` and
`EndsLE E g B`).
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartD

private theorem endsIccOrd_arg_between {E A B g : ℂ} (h₁ : ArgCCW E A B) (h₂ : ArgCCW A g B) :
    ArgCCW E A g ∧ ArgCCW E g B := by
  have hE := h₁.1
  have hA := h₁.2.1
  have hB := h₁.2.2.1
  have hg := h₂.2.1
  have h1 := h₁.2.2.2
  have h2 := h₂.2.2.2
  refine ⟨⟨hE, hA, hg, ?_⟩, ⟨hE, hg, hB, ?_⟩⟩ <;>
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    first
    | (exfalso; linarith only [a1, a2, b1, b2])
    | (left; constructor <;> linarith only [a1, a2, b1, b2])
    | (right; left; constructor <;> linarith only [a1, a2, b1, b2])
    | (right; right; constructor <;> linarith only [a1, a2, b1, b2])

theorem endsIccOrd_cut_of_between {E A B g : ℕ → ℤ × ℤ} (hEAB : EndsCCW E A B)
    (hAgB : EndsCCW A g B) : EndsCCW E A g ∧ EndsCCW E g B := by
  constructor
  · filter_upwards [hEAB, hAgB] with n hn hm
    obtain ⟨iE, ia, ib, hE, ha, hb, ho⟩ := hn
    obtain ⟨ja, jg, jb, ha', hg, hb', ho'⟩ := hm
    obtain rfl := ha.unique ha'
    obtain rfl := hb.unique hb'
    exact ⟨iE, ia, jg, hE, ha, hg, (endsIccOrd_arg_between ho ho').1⟩
  · filter_upwards [hEAB, hAgB] with n hn hm
    obtain ⟨iE, ia, ib, hE, ha, hb, ho⟩ := hn
    obtain ⟨ja, jg, jb, ha', hg, hb', ho'⟩ := hm
    obtain rfl := ha.unique ha'
    obtain rfl := hb.unique hb'
    exact ⟨iE, jg, ib, hE, hg, hb, (endsIccOrd_arg_between ho ho').2⟩

private theorem endsIccOrd_not_endsCCW_dup_left {E B : ℕ → ℤ × ℤ} : ¬ EndsCCW E E B := fun h =>
  h.not_swap h.rotate

theorem endsLE_of_endsIcc {E A B g : ℕ → ℤ × ℤ} (hord : EndsCCW E A B) (h : EndsIcc A B g) :
    EndsLE E A g ∧ EndsLE E g B := by
  rcases h with hc | hc | hc
  · exact ⟨Or.inl (PartA.coalesce_symmetric hc),
      Or.inr (Or.inr (PartB.Ideal.endsCCW_congr_snd (PartA.coalesce_symmetric hc) hord))⟩
  · exact ⟨Or.inr (Or.inr (PartB.Ideal.endsCCW_congr_thd (PartA.coalesce_symmetric hc) hord)),
      Or.inl hc⟩
  · obtain ⟨h1, h2⟩ := endsIccOrd_cut_of_between hord hc
    exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h2)⟩

theorem endsIcc_of_endsLE {E A B g : ℕ → ℤ × ℤ} (hord : EndsCCW E A B) (h₁ : EndsLE E A g)
    (h₂ : EndsLE E g B) : EndsIcc A B g := by
  rcases h₁ with hc | hc | h1
  · exact Or.inl (PartA.coalesce_symmetric hc)
  · exact absurd (PartB.Ideal.endsCCW_congr_snd hc hord) endsIccOrd_not_endsCCW_dup_left
  · rcases h₂ with hc | hc | h2
    · exact Or.inr (Or.inl hc)
    · exact absurd (PartB.Ideal.endsCCW_congr_thd hc h1) PartA.not_endsCCW_same
    · exact Or.inr (Or.inr (PartB.Transfer.endsCCW_trans_at_cut h1 h2))

end AhlbergHoffman.A2.PartD
