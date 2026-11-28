/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Order
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.PrefixOrder
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Closed rooted sectors and finite-prefix approximation

The sector and the lower-bound property of the exterior-cut order persist under
approximation by finite prefixes. The exterior ray is excluded explicitly; at the
cut itself the strict circular order has two different limiting sides.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- At a fixed root coalescence of geodesic rays is equality. -/
theorem coalesce_iff_eq_of_mem_rays {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) :
    Coalesce a b ↔ a = b := by
  constructor
  · exact eq_of_coalesce_of_mem_rays hω ha hb
  · rintro rfl
    exact ⟨0, 0, fun _ => rfl⟩

/-- Strict rooted circular comparisons are constant in a sufficiently long cylinder. -/
theorem endsCCW_iff_of_agreeUpTo {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a h k q : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hh : h ∈ rays ω x)
    (hk : k ∈ rays ω x) (hq : q ∈ rays ω x)
    (hak : a ≠ k) (hhk : h ≠ k)
    (hagree : AgreeUpTo q k (max (splitIndex a k) (splitIndex h k) + 1)) :
    EndsCCW a q h ↔ EndsCCW a k h := by
  by_cases hah : a = h
  · subst h
    exact iff_of_false PartA.not_endsCCW_same PartA.not_endsCCW_same
  have haq : a ≠ q := by
    intro he
    obtain ⟨_, hs⟩ := splitIndex_spec (ha.1.trans hk.1.symm) hak
    exact hs ((congrFun he _).trans (hagree _ (by omega)))
  have hhq : h ≠ q := by
    intro he
    obtain ⟨_, hs⟩ := splitIndex_spec (hh.1.trans hk.1.symm) hhk
    exact hs ((congrFun he _).trans (hagree _ (by omega)))
  rw [PartC.endsCCW_iff_treeSBtw hω ha hq hh haq hhq.symm hah,
    PartC.endsCCW_iff_treeSBtw hω ha hk hh hak hhk.symm hah]
  exact Transfer.treeSBtw_iff_of_agreeUpTo (Glue.isRay_planar hω.1 ha.2).adj
    (Glue.isRay_planar hω.1 hh.2).adj (Glue.isRay_planar hω.1 hk.2).adj
    (ha.1.trans hk.1.symm) (hh.1.trans hk.1.symm) hak hhk hagree

/-- A closed sector contains the prefix closure of each of its subsets. -/
theorem endsIcc_of_prefix_approx {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U a : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (ha : a ∈ rays ω x)
    (happrox : ∀ m, ∃ g ∈ rays ω x, EndsIcc L U g ∧ AgreeUpTo g a m) :
    EndsIcc L U a := by
  by_cases haL : a = L
  · exact Or.inl ((coalesce_iff_eq_of_mem_rays hω ha hL).2 haL)
  by_cases haU : a = U
  · exact Or.inr (Or.inl ((coalesce_iff_eq_of_mem_rays hω ha hU).2 haU))
  let m := max (splitIndex L a) (splitIndex U a) + 1
  obtain ⟨g, hg, hsect, hga⟩ := happrox m
  have hgneL : g ≠ L := by
    intro he
    obtain ⟨_, hs⟩ := splitIndex_spec (hL.1.trans ha.1.symm) (Ne.symm haL)
    exact hs ((congrFun he _).symm.trans (hga _ (by dsimp [m]; omega)))
  have hgneU : g ≠ U := by
    intro he
    obtain ⟨_, hs⟩ := splitIndex_spec (hU.1.trans ha.1.symm) (Ne.symm haU)
    exact hs ((congrFun he _).symm.trans (hga _ (by dsimp [m]; omega)))
  rcases hsect with hc | hc | ho
  · exact (hgneL ((coalesce_iff_eq_of_mem_rays hω hg hL).1 hc)).elim
  · exact (hgneU ((coalesce_iff_eq_of_mem_rays hω hg hU).1 hc)).elim
  · exact Or.inr (Or.inr ((endsCCW_iff_of_agreeUpTo hω hL hU ha hg
      (Ne.symm haL) (Ne.symm haU) hga).1 ho))

/-- The exterior cut does not belong to the reference sector. -/
theorem not_endsIcc_exterior {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U E : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) : ¬ EndsIcc L U E := by
  rintro (hc | hc | ho)
  · have he := (coalesce_iff_eq_of_mem_rays hω hE hL).1 hc
    exact PartA.not_endsCCW_same (he ▸ hext.rotate.rotate)
  · have he := (coalesce_iff_eq_of_mem_rays hω hE hU).1 hc
    exact PartA.not_endsCCW_same (he ▸ hext.rotate)
  · exact hext.rotate.rotate.not_swap ho

/-- Lower bounds in a cut chart persist in the prefix closure away from the cut. -/
theorem cut_lower_bound_of_prefix_approx {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {E h a : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hh : h ∈ rays ω x) (ha : a ∈ rays ω x)
    (haE : a ≠ E) (C : Set (ℕ → ℤ × ℤ))
    (happrox : ∀ m, ∃ g ∈ C, g ∈ rays ω x ∧ AgreeUpTo g a m)
    (hlower : ∀ g ∈ C, g ∈ rays ω x → h = g ∨ EndsCCW E h g) :
    h = a ∨ EndsCCW E h a := by
  by_cases hha : h = a
  · exact Or.inl hha
  let m := max (splitIndex h a) (splitIndex E a) + 1
  obtain ⟨g, hgC, hg, hga⟩ := happrox m
  rcases hlower g hgC hg with he | ho
  · obtain ⟨_, hs⟩ := splitIndex_spec (hh.1.trans ha.1.symm) hha
    exact (hs ((congrFun he _).trans (hga _ (by dsimp [m]; omega)))).elim
  · exact Or.inr (((endsCCW_iff_of_agreeUpTo hω hh hE ha hg
      hha (Ne.symm haE) hga).1 ho.rotate).rotate.rotate)

/-- The two rooted-infimum clauses determine at most one ray in a cut chart. -/
theorem rooted_infimum_unique {E a b : ℕ → ℤ × ℤ}
    (hab : a = b ∨ EndsCCW E a b) (hba : b = a ∨ EndsCCW E b a) : a = b := by
  rcases hab with he | ho
  · exact he
  rcases hba with he | ho'
  · exact he.symm
  · exact (ho.not_swap ho').elim

end AhlbergHoffman.A2.PartB.Ideal
