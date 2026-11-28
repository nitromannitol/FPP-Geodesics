/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.KonigSelAux

/-!
# König helpers: countably many measurable selections dense in every nonempty slice
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

theorem measurableSet_nonempty_dense_aux {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    {F : X → Set (ℕ → A)} (hF : IsFClosed F) : MeasurableSet {x | (F x).Nonempty} := by
  obtain ⟨E, hE, hFE⟩ := hF
  have : {x | (F x).Nonempty} = {x : X | ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty} := by
    ext x
    simp only [Set.mem_ofPred_eq, hFE]
  rw [this]
  exact measurableSet_nonempty_aux hE

/-- A neighbourhood of `η` contains a cylinder around `η`. -/
theorem exists_cylinder_subset_aux {A : Type*} [TopologicalSpace A] {η : ℕ → A} {t : Set (ℕ → A)}
    (ht : t ∈ nhds η) : ∃ k : ℕ, ∀ ξ : ℕ → A, (∀ i : Fin k, ξ i = η i) → ξ ∈ t := by
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, s, hs, hsub⟩ := ht
  obtain ⟨k, hk⟩ := hI.bddAbove
  refine ⟨k + 1, fun ξ hξ => hsub ?_⟩
  intro i hi
  have hik : i < k + 1 := Nat.lt_succ_of_le (hk hi)
  have := hξ ⟨i, hik⟩
  simp only at this
  rw [this]
  exact mem_of_mem_nhds (hs i)

theorem exists_measurable_dense_sel {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    [LinearOrder A] [TopologicalSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {F : X → Set (ℕ → A)} (hF : IsFClosed F) :
    ∃ r : ℕ → X → ℕ → A, (∀ i n, Measurable fun x => r i x n) ∧
        ∀ x, (F x).Nonempty → (∀ i, r i x ∈ F x) ∧ F x ⊆ closure (range fun i => r i x) := by
  classical
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_lexLeast_sel hF
  let W := Σ j, Fin j → A
  have : Countable W := by
    have : ∀ j, Finite (Fin j → A) := fun j => inferInstance
    infer_instance
  have : Nonempty W := ⟨⟨0, fun i => i.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat W
  let Fu : W → X → Set (ℕ → A) := fun u x => F x ∩ {ξ | ∀ i : Fin u.1, ξ i = u.2 i}
  have hFu : ∀ u : W, IsFClosed (Fu u) := fun u => isFClosed_inter_cylinder hF u.1 u.2
  have hsel : ∀ u : W, ∃ ζ : X → ℕ → A, (∀ n, Measurable fun x => ζ x n) ∧
      ∀ x, (Fu u x).Nonempty → ζ x ∈ Fu u x ∧ ∀ η ∈ Fu u x, ¬ LexLT η (ζ x) :=
    fun u => exists_measurable_lexLeast_sel (hFu u)
  choose ζ hζm hζ using hsel
  refine ⟨fun i x => if (Fu (e i) x).Nonempty then ζ (e i) x else ξ x, fun i n => ?_, fun x hx => ?_⟩
  · have h : Measurable fun x => if (Fu (e i) x).Nonempty then ζ (e i) x n else ξ x n :=
      Measurable.ite (measurableSet_nonempty_dense_aux (hFu (e i))) (hζm (e i) n) (hξm n)
    convert h using 2 with x
    dsimp only
    split_ifs <;> rfl
  · have mem : ∀ i, (fun i x => if (Fu (e i) x).Nonempty then ζ (e i) x else ξ x) i x ∈ F x := by
      intro i
      dsimp only
      split_ifs with h
      · exact ((hζ (e i) x h).1).1
      · exact (hξ x hx).1
    refine ⟨mem, fun η hη => ?_⟩
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨k, hk⟩ := exists_cylinder_subset_aux ht
    obtain ⟨i, hi⟩ := he ⟨k, fun j => η j⟩
    refine ⟨_, hk _ ?_, i, rfl⟩
    intro j
    dsimp only
    generalize e i = w at hi ⊢
    subst hi
    have hne : (Fu ⟨k, fun j => η j⟩ x).Nonempty := ⟨η, hη, fun j => rfl⟩
    rw [ite_eq_left hne]
    exact (hζ _ x hne).1.2 j

end AhlbergHoffman.Bigeo.Part1
