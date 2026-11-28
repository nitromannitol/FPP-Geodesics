/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinality of closed sets and condensation points in Cantor-type spaces

An uncountable closed subset of a Polish space has the cardinality of the continuum, and the set of
non-condensation points of a subset of `ℕ → α` (`α` countable) is countable.
-/

@[expose] public section

open Set Function

namespace AhlbergHoffman.A2.PartD

theorem card_eq_continuum_of_isClosed_of_not_countable {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {s : Set X} (hs : IsClosed s) (hc : ¬ s.Countable) :
    Cardinal.mk s = Cardinal.continuum := by
  apply le_antisymm
  · let B : Set (Set X) := TopologicalSpace.countableBasis X
    have hBc : B.Countable := TopologicalSpace.countable_countableBasis X
    have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
    have hinj : Injective (fun x : s => {b : B | (x : X) ∈ (b : Set X)}) := by
      intro x y hxy
      have key : ∀ b : B, (x : X) ∈ (b : Set X) ↔ (y : X) ∈ (b : Set X) := fun b =>
        Set.ext_iff.mp hxy b
      apply Subtype.ext
      apply Inseparable.eq
      rw [inseparable_iff_forall_isOpen]
      intro u hu
      constructor
      · intro hx
        obtain ⟨b, hb, hxb, hbu⟩ := hB.exists_subset_of_mem_open hx hu
        exact hbu ((key ⟨b, hb⟩).mp hxb)
      · intro hy
        obtain ⟨b, hb, hyb, hbu⟩ := hB.exists_subset_of_mem_open hy hu
        exact hbu ((key ⟨b, hb⟩).mpr hyb)
    have h1 := Cardinal.mk_le_of_injective hinj
    have h2 : Cardinal.mk (Set B) ≤ Cardinal.continuum := by
      have : Countable B := hBc.to_subtype
      rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
      exact Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_aleph0)
    exact h1.trans h2
  · obtain ⟨f, hfs, -, hf⟩ := hs.exists_nat_bool_injection_of_not_countable hc
    have h := Cardinal.lift_mk_le_lift_mk_of_injective
      (f := fun g : ℕ → Bool => (⟨f g, hfs ⟨g, rfl⟩⟩ : s))
      (fun a b h => hf (congrArg Subtype.val h))
    simpa using h

theorem countable_diff_condensation {α : Type*} [Countable α] (S : Set (ℕ → α)) :
    (S \ {g | ∀ n : ℕ, ¬ {h ∈ S | ∀ i < n, h i = g i}.Countable}).Countable := by
  let V : (Σ n : ℕ, Fin n → α) → Set (ℕ → α) := fun q =>
    {h ∈ S | ∀ (i : ℕ) (hi : i < q.1), h i = q.2 ⟨i, hi⟩}
  let W : (Σ n : ℕ, Fin n → α) → Set (ℕ → α) := fun q => {h | h ∈ V q ∧ (V q).Countable}
  have hW : (⋃ q, W q).Countable := by
    refine Set.countable_iUnion fun q => ?_
    by_cases h : (V q).Countable
    · exact h.mono fun x hx => hx.1
    · exact (Set.countable_empty).mono fun x hx => absurd hx.2 h
  refine hW.mono ?_
  intro g ⟨hgS, hg⟩
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hg
  obtain ⟨n, hn⟩ := hg
  refine Set.mem_iUnion.mpr ⟨⟨n, fun i => g i⟩, ?_⟩
  have hVeq : V ⟨n, fun i => g i⟩ = {h ∈ S | ∀ i < n, h i = g i} := rfl
  have hc : (V ⟨n, fun i => g i⟩).Countable := by rw [hVeq]; exact hn
  exact ⟨⟨hgS, fun i hi => rfl⟩, hc⟩

theorem not_countable_condensation_cylinder {α : Type*} [Countable α] (S : Set (ℕ → α))
    {g : ℕ → α} (hg : ∀ n : ℕ, ¬ {h ∈ S | ∀ i < n, h i = g i}.Countable) (n : ℕ) :
    ¬ {h ∈ S | (∀ m : ℕ, ¬ {h' ∈ S | ∀ i < m, h' i = h i}.Countable) ∧
        ∀ i < n, h i = g i}.Countable := by
  intro hE
  apply hg n
  refine (hE.union (countable_diff_condensation S)).mono ?_
  intro h ⟨hhS, hhn⟩
  by_cases hc : ∀ m : ℕ, ¬ {h' ∈ S | ∀ i < m, h' i = h i}.Countable
  · exact Or.inl ⟨hhS, hc, hhn⟩
  · exact Or.inr ⟨hhS, hc⟩

end AhlbergHoffman.A2.PartD
