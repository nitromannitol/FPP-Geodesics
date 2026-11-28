/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

/-!
# König helpers: prefix restriction and closure properties of `𝓕`-closed families

Restriction of a prefix word to a shorter prefix, closedness of the sets
of an `𝓕`-closed family, and closure of `𝓕`-closed families under finite unions and countable
intersections.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

/-- Restriction of a word of length `k + 1` to its prefix of length `j + 1`, `j ≤ k`. -/
def restrPrefix {A : Type*} {k : ℕ} (j : Fin (k + 1)) (u : Fin (k + 1) → A) : Fin (j + 1) → A :=
  fun i => u (Fin.castLE (by omega) i)

/-- The restriction of the length-`k+1` prefix of a sequence is its length-`j+1` prefix. -/
@[simp] theorem restrPrefix_prefix {A : Type*} {k : ℕ} (j : Fin (k + 1)) (ξ : ℕ → A) :
    restrPrefix j (fun i : Fin (k + 1) => ξ i) = fun i : Fin (j + 1) => ξ i := rfl

theorem isClosed_of_isFClosed {X A : Type*} [MeasurableSpace X] [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {F : X → Set (ℕ → A)} (hF : IsFClosed F) (x : X) :
    IsClosed (F x) := by
  obtain ⟨E, -, hE⟩ := hF
  rw [hE x]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (fun ξ : ℕ → A => fun i : Fin (k + 1) => ξ i) :=
    continuous_pi fun i => continuous_apply _
  exact (isClosed_discrete {u : Fin (k + 1) → A | x ∈ E k u}).preimage hc

theorem isFClosed_union {X A : Type*} [MeasurableSpace X] {F F' : X → Set (ℕ → A)}
    (hF : IsFClosed F) (hF' : IsFClosed F') : IsFClosed (fun x => F x ∪ F' x) := by
  obtain ⟨E, hE, hFE⟩ := hF
  obtain ⟨E', hE', hFE'⟩ := hF'
  refine ⟨fun k u => (⋂ j : Fin (k + 1), E j (restrPrefix j u)) ∪
    (⋂ j : Fin (k + 1), E' j (restrPrefix j u)), fun k u =>
    (MeasurableSet.iInter fun j => hE _ _).union (MeasurableSet.iInter fun j => hE' _ _), ?_⟩
  intro x
  ext ξ
  simp only [hFE, hFE', Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, restrPrefix_prefix]
  constructor
  · rintro (h | h) k
    · exact Or.inl fun j => h j
    · exact Or.inr fun j => h j
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := hn
    have hk₁ : k₁ < max k₁ k₂ + 1 := by omega
    have hk₂ : k₂ < max k₁ k₂ + 1 := by omega
    rcases h (max k₁ k₂) with h | h
    · exact h₁ (h ⟨k₁, hk₁⟩)
    · exact h₂ (h ⟨k₂, hk₂⟩)

theorem isFClosed_iInter {X A : Type*} [MeasurableSpace X] {G : ℕ → X → Set (ℕ → A)}
    (hG : ∀ m, IsFClosed (G m)) : IsFClosed (fun x => ⋂ m, G m x) := by
  choose E hE hGE using hG
  refine ⟨fun k u => ⋂ m : Fin (k + 1), ⋂ j : Fin (k + 1), E m j (restrPrefix j u), fun k u =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun j => hE _ _ _, ?_⟩
  intro x
  ext ξ
  simp only [hGE, Set.mem_iInter, Set.mem_ofPred_eq, restrPrefix_prefix]
  constructor
  · intro h k m j
    exact h m j
  · intro h m k'
    have h1 : m < max m k' + 1 := by omega
    have h2 : k' < max m k' + 1 := by omega
    exact h (max m k') ⟨m, h1⟩ ⟨k', h2⟩

end AhlbergHoffman.Bigeo.Part1
