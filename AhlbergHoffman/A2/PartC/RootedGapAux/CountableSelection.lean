/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RootedGapAux.Rays

/-! # Measurable choices from countable unions of compact fibers -/

@[expose] public section

open MeasureTheory Set Topology

namespace AhlbergHoffman.A2.PartC.RootedGapAux

/-- Select from the first nonempty member of a countable family of closed subsets of the compact
step-code space. The chosen index and every code coordinate are measurable. -/
theorem exists_measurable_countableClosedRayChoice {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (R : ℕ → X → (ℕ → Fin 4) → Prop)
    (hR : ∀ n, IsClosed {p : X × (ℕ → Fin 4) | R n p.1 p.2}) :
    ∃ N : X → ℕ, ∃ f : X → ℕ → Fin 4,
      Measurable N ∧ (∀ k, Measurable fun x => f x k) ∧
      ∀ x, (∃ n c, R n x c) → R (N x) x (f x) := by
  classical
  let : CompactSpace (ℕ → Fin 4) := Pi.compactSpace
  let E : ℕ → Set X := fun n => {x | ∃ c, R n x c}
  have hEclosed : ∀ n, IsClosed (E n) := by
    intro n
    have hproj : IsClosed (Prod.fst '' {p : X × (ℕ → Fin 4) | R n p.1 p.2}) :=
      (isClosedMap_fst_of_compactSpace (X := X) (Y := ℕ → Fin 4)) _ (hR n)
    have heq : Prod.fst '' {p : X × (ℕ → Fin 4) | R n p.1 p.2} = E n := by
      ext x
      constructor
      · rintro ⟨⟨x', c⟩, hc, rfl⟩
        exact ⟨c, hc⟩
      · rintro ⟨c, hc⟩
        exact ⟨(x, c), hc, rfl⟩
    rw [← heq]
    exact hproj
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (hEclosed n).measurableSet
  let hasAny : X → Prop := fun x => ∃ n, x ∈ E n
  let pred : X → ℕ → Prop := fun x n => x ∈ E n ∨ (n = 0 ∧ ¬ hasAny x)
  have hpred : ∀ n, MeasurableSet {x | pred x n} := by
    intro n
    by_cases hn : n = 0
    · subst n
      have hnone : MeasurableSet {x | ¬ hasAny x} := by
        have heq : {x | ¬ hasAny x} = (⋃ n, E n)ᶜ := by
          ext x
          simp [hasAny]
        rw [heq]
        exact (MeasurableSet.iUnion hEm).compl
      have heq : {x | pred x 0} = E 0 ∪ {x | ¬ hasAny x} := by
        ext x
        simp [pred]
      rw [heq]
      exact (hEm 0).union hnone
    · simpa [pred, hn] using hEm n
  have hpred_exists : ∀ x, ∃ n, pred x n := by
    intro x
    by_cases hx : hasAny x
    · obtain ⟨n, hn⟩ := hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, hx⟩⟩
  let N : X → ℕ := fun x => Nat.find (hpred_exists x)
  have hNm : Measurable N := measurable_find hpred_exists hpred
  have hNgood : ∀ x, hasAny x → x ∈ E (N x) := by
    intro x hx
    have hs := Nat.find_spec (hpred_exists x)
    rcases hs with hgood | ⟨hzero, hnone⟩
    · exact hgood
    · exact False.elim (hnone hx)
  choose f hfcoord hfsel using fun n =>
    exists_measurable_closedRayCodeChoice (R n) (hR n)
  refine ⟨N, fun x => f (N x) x, hNm, ?_, ?_⟩
  · intro k
    apply measurable_to_countable'
    intro d
    change MeasurableSet {x | f (N x) x k = d}
    have heq : {x | f (N x) x k = d} =
        ⋃ n, {x | N x = n} ∩ {x | f n x k = d} := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨N x, rfl, hx⟩
      · rintro ⟨n, hN, hf⟩
        rw [hN]
        exact hf
    rw [heq]
    apply MeasurableSet.iUnion
    intro n
    exact (measurableSet_eq_fun hNm measurable_const).inter
      (measurableSet_eq_fun (hfcoord n k) measurable_const)
  · intro x hx
    obtain ⟨n, c, hc⟩ := hx
    have hAny : hasAny x := ⟨n, ⟨c, hc⟩⟩
    have hN : x ∈ E (N x) := hNgood x hAny
    change ∃ c, R (N x) x c at hN
    exact hfsel (N x) x hN

end AhlbergHoffman.A2.PartC.RootedGapAux
