/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Pruning a finite selected set to one separated set

Every discarded value has a
retained neighbor at least as large. No factor counting several chains occurs.
-/

public noncomputable section

open Finset
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem exists_separated_dominating_subset {ι : Type*} [DecidableEq ι] (S : Finset ι) (Y : ι → ℝ≥0)
    (R : ι → ι → Prop) (hR : ∀ {z w}, R z w → R w z) :
    ∃ K ⊆ S, (K : Set ι).Pairwise (fun z w => ¬R z w) ∧
      ∀ z ∈ S \ K, ∃ w ∈ K, R z w ∧ Y z ≤ Y w := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hmax⟩ := S.exists_max_image Y hS
    let A := S.filter (fun z => z ≠ x ∧ ¬R z x)
    have hA : A ⊂ S := by
      apply ssubset_iff_subset_ne.2
      refine ⟨filter_subset _ _, ?_⟩
      intro heq
      have hxA : x ∈ A := heq.symm ▸ hx
      exact (mem_filter.1 hxA).2.1 rfl
    obtain ⟨K, hK, hsep, hcover⟩ := ih A hA
    refine ⟨insert x K, insert_subset hx (hK.trans hA.1), ?_, ?_⟩
    · intro z hz w hw hne
      rcases mem_insert.1 hz with rfl | hzK
      · rcases mem_insert.1 hw with rfl | hw
        · exact (hne rfl).elim
        · exact fun h => (mem_filter.1 (hK hw)).2.2 (hR h)
      · rcases mem_insert.1 hw with rfl | hw
        · exact (mem_filter.1 (hK hzK)).2.2
        · exact hsep hzK hw hne
    · intro z hz
      obtain ⟨hzS, hzK⟩ := mem_sdiff.1 hz
      have hzx : z ≠ x := fun heq => hzK (mem_insert.2 (Or.inl heq))
      by_cases hnear : R z x
      · exact ⟨x, mem_insert_self _ _, hnear, hmax z hzS⟩
      · have hzA : z ∈ A := mem_filter.2 ⟨hzS, hzx, hnear⟩
        obtain ⟨w, hw, hzw, hY⟩ := hcover z (mem_sdiff.2 ⟨hzA, fun h => hzK (mem_insert_of_mem h)⟩)
        exact ⟨w, mem_insert_of_mem hw, hzw, hY⟩
  · have hz : S = ∅ := not_nonempty_iff_eq_empty.1 hS
    subst S
    exact ⟨∅, Subset.refl _, by simp, by simp⟩

/-- One retained reward plus the discarded collision reward bounds the whole
selected reward. -/
theorem pruning_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (Y D : ι → ℝ≥0)
    (R : ι → ι → Prop) (hR : ∀ {z w}, R z w → R w z)
    (hD : ∀ z ∈ S, (∃ w ∈ S, R z w ∧ Y z ≤ Y w) → Y z ≤ D z) :
    ∃ K ⊆ S, (K : Set ι).Pairwise (fun z w => ¬R z w) ∧
      (∑ z ∈ S, Y z) ≤ (∑ z ∈ K, Y z) + ∑ z ∈ S, D z := by
  classical
  obtain ⟨K, hK, hsep, hcover⟩ := exists_separated_dominating_subset S Y R hR
  refine ⟨K, hK, hsep, ?_⟩
  have hdrop : ∑ z ∈ S \ K, Y z ≤ ∑ z ∈ S, D z := by
    calc
      (∑ z ∈ S \ K, Y z) ≤ ∑ z ∈ S \ K, D z := by
        apply sum_le_sum
        intro z hz
        obtain ⟨w, hw, hzw, hy⟩ := hcover z hz
        exact hD z (mem_sdiff.1 hz).1 ⟨w, hK hw, hzw, hy⟩
      _ ≤ ∑ z ∈ S, D z := sum_le_sum_of_subset (Finset.sdiff_subset)
  have heq := sum_sdiff hK (f := Y)
  calc ∑ z ∈ S, Y z = (∑ z ∈ K, Y z) + ∑ z ∈ S \ K, Y z := by rw [← heq, add_comm]
    _ ≤ _ := add_le_add le_rfl hdrop

end AhlbergHoffman.Strict.R415.P4
