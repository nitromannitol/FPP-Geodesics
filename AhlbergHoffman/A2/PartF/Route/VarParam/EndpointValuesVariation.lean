/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FiniteVariation
public import Mathlib.Order.Antisymmetrization

/-!
# Variation over disjoint ordered intervals

The deterministic summation step for the sum of the variation lengths.
-/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem sum_variation_le_union {α ι : Type*} [LinearOrder α] (f : α → ℝ)
    (l u : ι → α) (s : Finset ι) (hlu : ∀ i ∈ s, l i ≤ u i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i < l j ∨ u j < l i) :
    ∑ i ∈ s, eVariationOn f (Icc (l i) (u i)) ≤
      eVariationOn f (⋃ i ∈ s, Icc (l i) (u i)) := by
  classical
  revert hlu hsep
  refine Finset.strongInductionOn s ?_
  intro s ih hlu hsep
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hamin⟩ := s.exists_min_image l hs
    have hrest := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun i hi => hlu i (Finset.mem_of_mem_erase hi))
      (fun i hi j hj => hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
    have hleft : ∀ x ∈ Icc (l a) (u a), ∀ y ∈ ⋃ i ∈ s.erase a, Icc (l i) (u i), x ≤ y := by
      intro x hx y hy
      simp only [mem_iUnion] at hy
      obtain ⟨i, hi, hy⟩ := hy
      have his := Finset.mem_of_mem_erase hi
      have hne := (Finset.mem_erase.1 hi).1
      rcases hsep a ha i his hne.symm with h | h
      · exact hx.2.trans (h.le.trans hy.1)
      · exact (not_lt_of_ge ((hamin i his).trans (hlu i his)) h).elim
    have hunion : (⋃ i ∈ s, Icc (l i) (u i)) =
        Icc (l a) (u a) ∪ ⋃ i ∈ s.erase a, Icc (l i) (u i) := by
      simpa only [Finset.insert_erase ha] using
        (Finset.set_biUnion_insert (s := s.erase a) (a := a) (t := fun i => Icc (l i) (u i)))
    rw [← Finset.add_sum_erase s _ ha, hunion]
    exact (add_le_add_right hrest _).trans (by simpa only [add_comm, union_comm] using eVariationOn.add_le_union f hleft)
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [he, Finset.sum_empty]
    exact bot_le

theorem tsum_variation_le {α ι : Type*} [LinearOrder α] (f : α → ℝ)
    (l u : ι → α) (hlu : ∀ i, l i ≤ u i)
    (hsep : ∀ i j, i ≠ j → u i < l j ∨ u j < l i) :
    ∑' i, eVariationOn f (Icc (l i) (u i)) ≤ eVariationOn f univ := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  exact (sum_variation_le_union f l u s (fun i _ => hlu i)
    (fun i _ j _ => hsep i j)).trans (eVariationOn.mono f (subset_univ _))

end VarParamAux
end AhlbergHoffman.A2.PartF
