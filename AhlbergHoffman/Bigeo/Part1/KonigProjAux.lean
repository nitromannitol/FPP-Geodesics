/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.KonigAux
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Constructions

/-!
# König helpers: the cumulative sets `Ẽ` and the projection of an `𝓕`-closed family

For `E k u` as in `IsFClosed`, `cumE E k u = ⋂_{j ≤ k} E j (u|j)`; the set `{x | (F x).Nonempty}` is
`⋂ k, ⋃ u, cumE E k u`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

/-- The cumulative set `Ẽ k u = ⋂_{j ≤ k} E j (u|[0, j+1))`. -/
def cumE {X A : Type*} (E : (k : ℕ) → (Fin (k + 1) → A) → Set X) (k : ℕ) (u : Fin (k + 1) → A) :
    Set X :=
  ⋂ j : Fin (k + 1), E j (restrPrefix j u)

theorem measurableSet_cumE {X A : Type*} [MeasurableSpace X] {E : (k : ℕ) → (Fin (k + 1) → A) → Set X}
    (hE : ∀ k u, MeasurableSet (E k u)) (k : ℕ) (u : Fin (k + 1) → A) :
    MeasurableSet (cumE E k u) :=
  MeasurableSet.iInter fun _ => hE _ _

theorem mem_cumE_prefix {X A : Type*} {E : (k : ℕ) → (Fin (k + 1) → A) → Set X} (x : X) (k : ℕ)
    (ξ : ℕ → A) :
    x ∈ cumE E k (fun i : Fin (k + 1) => ξ i) ↔ ∀ j ≤ k, x ∈ E j (fun i : Fin (j + 1) => ξ i) := by
  simp only [cumE, Set.mem_iInter, restrPrefix_prefix]
  exact ⟨fun h j hj => h ⟨j, by omega⟩, fun h j => h j (by omega)⟩

theorem mem_of_forall_cumE {X A : Type*} {E : (k : ℕ) → (Fin (k + 1) → A) → Set X} (x : X)
    (ξ : ℕ → A) (h : ∀ k, x ∈ E k (fun i : Fin (k + 1) => ξ i)) (k : ℕ) :
    x ∈ cumE E k (fun i : Fin (k + 1) => ξ i) :=
  (mem_cumE_prefix x k ξ).2 fun j _ => h j

theorem nonempty_iff_forall_exists_cumE {X A : Type*} [Finite A] [Nonempty A]
    {E : (k : ℕ) → (Fin (k + 1) → A) → Set X} (x : X) :
    ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty ↔ ∀ k, ∃ u, x ∈ cumE E k u := by
  constructor
  · rintro ⟨ξ, hξ⟩ k
    exact ⟨_, mem_of_forall_cumE x ξ hξ k⟩
  · intro h
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    let C : ℕ → Set (ℕ → A) := fun k =>
      {ξ | x ∈ cumE E k (fun i : Fin (k + 1) => ξ i)}
    have hCeq : ∀ k, C k = ⋂ j : ℕ, ⋂ (_ : j ≤ k), {ξ | x ∈ E j (fun i : Fin (j + 1) => ξ i)} := by
      intro k
      ext ξ
      simp only [C, mem_cumE_prefix, Set.mem_ofPred_eq, Set.mem_iInter]
    have hcl : ∀ j, IsClosed {ξ : ℕ → A | x ∈ E j (fun i : Fin (j + 1) => ξ i)} := by
      intro j
      have hc : Continuous (fun ξ : ℕ → A => fun i : Fin (j + 1) => ξ i) :=
        continuous_pi fun i => continuous_apply _
      exact (isClosed_discrete {u : Fin (j + 1) → A | x ∈ E j u}).preimage hc
    have hCcl : ∀ k, IsClosed (C k) := fun k => by
      rw [hCeq]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => hcl j
    have hanti : ∀ k, C (k + 1) ⊆ C k := by
      intro k ξ hξ
      simp only [C, mem_cumE_prefix, Set.mem_ofPred_eq] at hξ ⊢
      exact fun j hj => hξ j (by omega)
    have hne : ∀ k, (C k).Nonempty := by
      intro k
      obtain ⟨u, hu⟩ := h k
      refine ⟨fun i => if hi : i < k + 1 then u ⟨i, hi⟩ else a, ?_⟩
      have : (fun i : Fin (k + 1) => (fun i => if hi : i < k + 1 then u ⟨i, hi⟩ else a) (i : ℕ)) = u := by
        funext i
        exact dite_eq_left i.isLt
      simp only [C, Set.mem_ofPred_eq, this]
      exact hu
    have : CompactSpace A := Finite.compactSpace
    obtain ⟨ξ, hξ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hanti hne
      (hCcl 0).isCompact hCcl
    exact ⟨ξ, fun k => by
      have := (mem_cumE_prefix x k ξ).1 (Set.mem_iInter.1 hξ k) k le_rfl
      exact this⟩

theorem measurableSet_nonempty_aux {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    {E : (k : ℕ) → (Fin (k + 1) → A) → Set X} (hE : ∀ k u, MeasurableSet (E k u)) :
    MeasurableSet {x : X | ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty} := by
  have : {x : X | ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty} =
      ⋂ k, ⋃ u : Fin (k + 1) → A, cumE E k u := by
    ext x
    simp only [Set.mem_ofPred_eq, nonempty_iff_forall_exists_cumE, Set.mem_iInter, Set.mem_iUnion]
  rw [this]
  have : ∀ k, Finite (Fin (k + 1) → A) := fun k => inferInstance
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun u => measurableSet_cumE hE k u

end AhlbergHoffman.Bigeo.Part1
