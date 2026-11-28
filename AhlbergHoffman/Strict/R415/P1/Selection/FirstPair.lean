/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Set.Finite.Lemmas

/-! # Measurable first pairs in finite sets of occurrences

Minimize the first integer
occurrence, then the second; do not order physical vertex names.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P1

def FirstPair (E : ℤ → ℤ → Prop) (i j : ℤ) : Prop :=
  E i j ∧ (∀ k l, E k l → i ≤ k) ∧ ∀ l, E i l → j ≤ l

theorem exists_firstPair (E : ℤ → ℤ → Prop)
    (hf : {p : ℤ × ℤ | E p.1 p.2}.Finite) (hn : ∃ i j, E i j) :
    ∃ p : ℤ × ℤ, FirstPair E p.1 p.2 := by
  obtain ⟨i, j, hij⟩ := hn
  obtain ⟨⟨i₀, j₀⟩, h₀, hmin⟩ := Set.exists_min_image _ Prod.fst hf ⟨(i, j), hij⟩
  let S : Set (ℤ × ℤ) := {p | E p.1 p.2 ∧ p.1 = i₀}
  have hs : S.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨⟨i₁, j₁⟩, h₁, hmin'⟩ := Set.exists_min_image S Prod.snd hs ⟨(i₀, j₀), h₀, rfl⟩
  have hi : i₁ = i₀ := h₁.2
  subst i₁
  exact ⟨(i₀, j₁), h₁.1, fun k l h => hmin (k, l) h,
    fun l h => hmin' (i₀, l) ⟨h, rfl⟩⟩

theorem FirstPair.unique {E : ℤ → ℤ → Prop} {i j k l : ℤ}
    (h : FirstPair E i j) (h' : FirstPair E k l) : (i, j) = (k, l) := by
  have hi : i = k := le_antisymm (h.2.1 k l h'.1) (h'.2.1 i j h.1)
  subst k
  exact Prod.ext rfl (le_antisymm (h.2.2 l h'.1) (h'.2.2 j h.1))

def firstPair {Ω : Type*} (E : Ω → ℤ → ℤ → Prop)
    (hf : ∀ ω, {p : ℤ × ℤ | E ω p.1 p.2}.Finite) (hn : ∀ ω, ∃ i j, E ω i j)
    (ω : Ω) : ℤ × ℤ := Classical.choose (exists_firstPair (E ω) (hf ω) (hn ω))

theorem firstPair_spec {Ω : Type*} (E : Ω → ℤ → ℤ → Prop)
    (hf : ∀ ω, {p : ℤ × ℤ | E ω p.1 p.2}.Finite) (hn : ∀ ω, ∃ i j, E ω i j) (ω : Ω) :
    FirstPair (E ω) (firstPair E hf hn ω).1 (firstPair E hf hn ω).2 :=
  Classical.choose_spec (exists_firstPair (E ω) (hf ω) (hn ω))

theorem firstPair_eq_iff {Ω : Type*} (E : Ω → ℤ → ℤ → Prop)
    (hf : ∀ ω, {p : ℤ × ℤ | E ω p.1 p.2}.Finite) (hn : ∀ ω, ∃ i j, E ω i j)
    (ω : Ω) (p : ℤ × ℤ) : firstPair E hf hn ω = p ↔ FirstPair (E ω) p.1 p.2 := by
  constructor
  · intro h
    rw [← h]
    exact firstPair_spec E hf hn ω
  · intro h
    exact (firstPair_spec E hf hn ω).unique h

theorem measurableSet_firstPair {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → ℤ → ℤ → Prop) (hE : ∀ i j, MeasurableSet {ω | E ω i j}) (i j : ℤ) :
    MeasurableSet {ω | FirstPair (E ω) i j} := by
  have hmin : MeasurableSet {ω | ∀ k l, E ω k l → i ≤ k} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro l
    by_cases h : i ≤ k
    · simp only [h, implies_true, Set.ofPred_true, MeasurableSet.univ]
    · simpa only [h, imp_false, Set.compl_ofPred] using (hE k l).compl
  have hmin' : MeasurableSet {ω | ∀ l, E ω i l → j ≤ l} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    by_cases h : j ≤ l
    · simp only [h, implies_true, Set.ofPred_true, MeasurableSet.univ]
    · simpa only [h, imp_false, Set.compl_ofPred] using (hE i l).compl
  simpa only [FirstPair, Set.ofPred_and] using (hE i j).inter (hmin.inter hmin')

theorem measurable_firstPair {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → ℤ → ℤ → Prop) (hE : ∀ i j, MeasurableSet {ω | E ω i j})
    (hf : ∀ ω, {p : ℤ × ℤ | E ω p.1 p.2}.Finite) (hn : ∀ ω, ∃ i j, E ω i j) :
    Measurable (firstPair E hf hn) := by
  apply measurable_to_countable'
  intro p
  have heq : firstPair E hf hn ⁻¹' {p} = {ω | FirstPair (E ω) p.1 p.2} := by
    ext ω
    exact firstPair_eq_iff E hf hn ω p
  rw [heq]
  exact measurableSet_firstPair E hE p.1 p.2

/-- Integer changes of occurrence origins preserve the prescribed first-pair order. -/
theorem FirstPair.translate {E F : ℤ → ℤ → Prop} {i j : ℤ}
    (h : FirstPair E i j) (a b : ℤ) (hEF : ∀ k l, F (k + a) (l + b) ↔ E k l) :
    FirstPair F (i + a) (j + b) := by
  refine ⟨(hEF i j).mpr h.1, ?_, ?_⟩
  · intro k l hkl
    have he : E (k - a) (l - b) := (hEF (k - a) (l - b)).mp (by simpa only [sub_add_cancel] using hkl)
    have hm := h.2.1 (k - a) (l - b) he
    omega
  · intro l hil
    have he : E i (l - b) := (hEF i (l - b)).mp (by simpa only [sub_add_cancel] using hil)
    have hm := h.2.2 (l - b) he
    omega

end AhlbergHoffman.Strict.R415.P1
