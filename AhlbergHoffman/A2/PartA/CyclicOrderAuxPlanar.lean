/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Reading stabilized end order in a rooted planar tree
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem treeLike_symm {g h : ℕ → ℤ × ℤ} (ht : TreeLike g h) : TreeLike h g := by
  intro i j he
  obtain ⟨hji, hp⟩ := ht j i he.symm
  exact ⟨hji.symm, fun k hk => (hp k (by omega)).symm⟩

theorem finite_inter_of_treeLike_ne {g h : ℕ → ℤ × ℤ} (ht : TreeLike g h)
    (h0 : g 0 = h 0) (hne : g ≠ h) : (range g ∩ range h).Finite := by
  apply ((finite_Iic (splitIndex g h)).image g).subset
  rintro z ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
  refine ⟨i, ?_, rfl⟩
  change i ≤ splitIndex g h
  by_contra hi
  exact ht.ne_of_lt_left h0 hne (by omega) hj.symm

theorem endsCCW_iff_treeSBtw {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) :
    EndsCCW a g b ↔ TreeSBtw a g b := by
  refine ⟨treeSBtw_of_endsCCW ha hg hb hga hba hag hgb hab hne hag' hgb', ?_⟩
  intro ht
  rcases endsCCW_or_endsCCW_of_finite_intersections ha hg hb
      (finite_inter_of_treeLike_ne hag hga.symm hag')
      (finite_inter_of_treeLike_ne hgb (hga.trans hba.symm) hgb')
      (finite_inter_of_treeLike_ne hab hba.symm hne) with ho | ho
  · exact ho
  · exact False.elim (treeSBtw_not_swap ht
      (treeSBtw_of_endsCCW ha hb hg hba hga hab (treeLike_symm hgb) hag hag' hne hgb'.symm ho))

theorem endsCCW_iff_cyclic_eventuallyBelow {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b)
    (hsa : Tendsto (fun n => (a n).1) atTop atTop)
    (hsg : Tendsto (fun n => (g n).1) atTop atTop)
    (hsb : Tendsto (fun n => (b n).1) atTop atTop) :
    EndsCCW a g b ↔
      EventuallyBelow a g ∧ EventuallyBelow g b ∨
        EventuallyBelow g b ∧ EventuallyBelow b a ∨
        EventuallyBelow b a ∧ EventuallyBelow a g := by
  exact (endsCCW_iff_treeSBtw ha hg hb hga hba hag hgb hab hne hag' hgb').trans
    (treeSBtw_iff_eventuallyBelow ha hg hb hga hba hag hgb hab hag' hgb' hne hsa hsg hsb)

/-- Uniform strict angular separation of three tails gives their end order.
The three time indices are independent. -/
theorem endsCCW_of_eventually_argCCW {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : Function.Injective g₁) (h₂ : Function.Injective g₂) (h₃ : Function.Injective g₃)
    (horder : ∃ N : ℕ, ∀ i j k, N ≤ i → N ≤ j → N ≤ k →
      ArgCCW ⟨((g₁ i).1 : ℝ), ((g₁ i).2 : ℝ)⟩
        ⟨((g₂ j).1 : ℝ), ((g₂ j).2 : ℝ)⟩ ⟨((g₃ k).1 : ℝ), ((g₃ k).2 : ℝ)⟩) :
    EndsCCW g₁ g₂ g₃ := by
  obtain ⟨N, hN⟩ := horder
  filter_upwards [eventually_exists_isLastVisit_of_injective h₁,
    eventually_exists_isLastVisit_of_injective h₂, eventually_exists_isLastVisit_of_injective h₃,
    eventually_le_isLastVisit g₁ N, eventually_le_isLastVisit g₂ N,
    eventually_le_isLastVisit g₃ N] with n hn₁ hn₂ hn₃ hle₁ hle₂ hle₃
  obtain ⟨i, hi⟩ := hn₁
  obtain ⟨j, hj⟩ := hn₂
  obtain ⟨k, hk⟩ := hn₃
  exact ⟨i, j, k, hi, hj, hk, hN i j k (hle₁ i hi) (hle₂ j hj) (hle₃ k hk)⟩

end AhlbergHoffman.A2.PartA
