/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.Coalesce
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Finite end classes for the prescribed-group exclusion -/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

theorem noLine_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

theorem noLine_coalesce_trans {g h k : ℕ → ℤ × ℤ} (h₁ : Coalesce g h)
    (h₂ : Coalesce h k) : Coalesce g k := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, d + b, fun n => ?_⟩
  calc
    g (a + c + n) = g (a + (c + n)) := by congr 1; omega
    _ = h (b + (c + n)) := hab _
    _ = h (c + (b + n)) := by congr 1; omega
    _ = k (d + (b + n)) := hcd _
    _ = k (d + b + n) := by congr 1; omega

/-- The three-index formulation of exclusion implies that some pair of any triple coalesces. -/
theorem noLine_triple_or {α : Type*} (M : Set α) (R : α → α → Prop)
    (hs : ∀ a b, R a b → R b a)
    (hthree : ∀ f : Fin 3 → α, (∀ i, f i ∈ M) →
      ¬ (∀ i j, i ≠ j → ¬ R (f i) (f j))) :
    ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, R a b ∨ R a c ∨ R b c := by
  intro a ha b hb c hc
  by_contra h
  have hab : ¬ R a b := fun hr => h (Or.inl hr)
  have hac : ¬ R a c := fun hr => h (Or.inr (Or.inl hr))
  have hbc : ¬ R b c := fun hr => h (Or.inr (Or.inr hr))
  apply hthree ![a, b, c] (by intro i; fin_cases i <;> assumption)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | exact hab | exact hac | exact hbc |
    exact fun hr => hab (hs _ _ hr) | exact fun hr => hac (hs _ _ hr) |
    exact fun hr => hbc (hs _ _ hr)

/-- Excluding three distinct classes gives a finite list of representatives. -/
theorem noLine_finite_cover {α : Type*} (M : Set α) (R : α → α → Prop)
    (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, R a b ∨ R a c ∨ R b c) :
    ∃ S : Set α, S.Finite ∧ S ⊆ M ∧ ∀ a ∈ M, ∃ b ∈ S, R a b := by
  classical
  by_cases hM : M.Nonempty
  · obtain ⟨a, ha⟩ := hM
    by_cases hall : ∀ b ∈ M, R b a
    · exact ⟨{a}, finite_singleton a, singleton_subset_iff.2 ha,
        fun b hb => ⟨a, mem_singleton a, hall b hb⟩⟩
    · push Not at hall
      obtain ⟨b, hb, hba⟩ := hall
      refine ⟨{a, b}, (finite_singleton b).insert a, ?_, ?_⟩
      · intro c hc
        rcases mem_insert_iff.1 hc with rfl | hc
        · exact ha
        · exact (mem_singleton_iff.1 hc) ▸ hb
      · intro c hc
        rcases ht c hc a ha b hb with h | h | h
        · exact ⟨a, mem_insert a _, h⟩
        · exact ⟨b, mem_insert_of_mem _ (mem_singleton b), h⟩
        · exact (hba (hs _ _ h)).elim
  · exact ⟨∅, finite_empty, empty_subset _, fun a ha => (hM ⟨a, ha⟩).elim⟩

/-- Two families with no triple of distinct classes have only finitely many pairs of classes.
If each pair has a bounded set of row indices, all the marks are bounded. -/
theorem noLine_bddAbove_of_two_relations (M : Set ℤ) (R₁ R₂ : ℤ → ℤ → Prop)
    (hs₁ : ∀ a b, R₁ a b → R₁ b a) (hs₂ : ∀ a b, R₂ a b → R₂ b a)
    (htr₁ : ∀ a b c, R₁ a b → R₁ b c → R₁ a c)
    (htr₂ : ∀ a b c, R₂ a b → R₂ b c → R₂ a c)
    (ht₁ : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, R₁ a b ∨ R₁ a c ∨ R₁ b c)
    (ht₂ : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, R₂ a b ∨ R₂ a c ∨ R₂ b c)
    (hb : ∀ c ∈ M, BddAbove {i | i ∈ M ∧ R₁ i c ∧ R₂ i c}) : BddAbove M := by
  classical
  obtain ⟨S, hS, -, hSc⟩ := noLine_finite_cover M R₁ hs₁ ht₁
  obtain ⟨T, hT, -, hTc⟩ := noLine_finite_cover M R₂ hs₂ ht₂
  let C (a b : ℤ) : Set ℤ := {i | i ∈ M ∧ R₁ i a ∧ R₂ i b}
  have hC (a b : ℤ) : BddAbove (C a b) := by
    by_cases h : (C a b).Nonempty
    · obtain ⟨c, hcM, hc₁, hc₂⟩ := h
      apply (hb c hcM).mono
      rintro i ⟨hiM, hi₁, hi₂⟩
      exact ⟨hiM, htr₁ _ _ _ hi₁ (hs₁ _ _ hc₁), htr₂ _ _ _ hi₂ (hs₂ _ _ hc₂)⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 h]
      exact bddAbove_empty
  have hbound : BddAbove (⋃ a ∈ S, ⋃ b ∈ T, C a b) :=
    hS.bddAbove_biUnion.2 fun a _ => hT.bddAbove_biUnion.2 fun b _ => hC a b
  apply hbound.mono
  intro i hi
  obtain ⟨a, ha, hia⟩ := hSc i hi
  obtain ⟨b, hb, hib⟩ := hTc i hi
  exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨ha, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hb, hi, hia, hib⟩⟩⟩⟩

end AhlbergHoffman.A2.Prescribed
