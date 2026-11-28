/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Lattice.Nat

/-!
# The value at the next mark

Auxiliary lemmas for `lintegral_ofReal_next_mark_le`. For a map `θ` and a set `M` of marks, the first return
index of `ω` is `sInf {j | 0 < j ∧ θ^[j] ω ∈ M}`. It is a measurable function of `ω` when `θ` and `M` are
measurable, so the value `D ω (first return index)` at the next mark, cut off to the marks having a later mark,
is measurable. For consecutive marks `i < j` along `ω` the first return index of `θ^[i] ω` is `j - i`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ExpectedNextMarkExcessAux

variable {Ω : Type*}

/-- The set of indices `j` at which the iterate `θ^[j] ω` is a mark, as a set of `ω`, is measurable. -/
lemma measurableSet_iterate_mem [MeasurableSpace Ω] {θ : Ω → Ω} (hθ : Measurable θ) {M : Set Ω}
    (hM : MeasurableSet M) (j : ℕ) :
    MeasurableSet {ω | θ^[j] ω ∈ M} :=
  (hθ.iterate j) hM

/-- The first return index to the marks `M` is a measurable function of the starting point. -/
lemma measurable_sInf_return [MeasurableSpace Ω] {θ : Ω → Ω} (hθ : Measurable θ) {M : Set Ω}
    (hM : MeasurableSet M) :
    Measurable fun ω => sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M} := by
  refine measurable_to_countable' fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω => sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}) ⁻¹' {0} =
        ⋂ j : ℕ, ⋂ (_ : 0 < j), {ω | θ^[j] ω ∈ M}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Nat.sInf_eq_zero, mem_iInter, mem_compl_iff,
        mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | h) j hj hjM
        · exact absurd h (lt_irrefl 0)
        · exact (h ▸ (⟨hj, hjM⟩ : j ∈ {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}) : j ∈ (∅ : Set ℕ))
      · intro h
        right
        refine eq_empty_iff_forall_notMem.2 fun j hj => h j hj.1 hj.2
    rw [h0]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_iterate_mem hθ hM j).compl
  · have hn' : (fun ω => sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}) ⁻¹' {n} =
        {ω | θ^[n] ω ∈ M} ∩ ⋂ m : ℕ, ⋂ (_ : 0 < m ∧ m < n), {ω | θ^[m] ω ∈ M}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        mem_compl_iff]
      constructor
      · intro h
        have hne : {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne, Nat.sInf_empty] at h
          omega
        have hmem := Nat.sInf_mem hne
        rw [h] at hmem
        refine ⟨hmem.2, fun m hm hmM => ?_⟩
        have hlt : m < sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M} := by rw [h]; exact hm.2
        exact Nat.notMem_of_lt_sInf hlt ⟨hm.1, hmM⟩
      · rintro ⟨hnM, h⟩
        have hmem : n ∈ {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M} := ⟨hn, hnM⟩
        refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n, hmem⟩ ?_)
        rintro k ⟨hk0, hk⟩
        by_contra hlt
        exact h k ⟨hk0, not_le.1 hlt⟩ hk
    rw [hn']
    exact (measurableSet_iterate_mem hθ hM n).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => (measurableSet_iterate_mem hθ hM m).compl)

/-- The event that some later iterate is a mark is measurable. -/
lemma measurableSet_return_nonempty [MeasurableSpace Ω] {θ : Ω → Ω} (hθ : Measurable θ) {M : Set Ω}
    (hM : MeasurableSet M) :
    MeasurableSet {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}.Nonempty} := by
  have : {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}.Nonempty} = ⋃ j : ℕ, ⋃ (_ : 0 < j), {ω | θ^[j] ω ∈ M} := by
    ext ω
    simp only [mem_ofPred_eq, Set.Nonempty, mem_iUnion]
    constructor
    · rintro ⟨j, hj, hjM⟩
      exact ⟨j, hj, hjM⟩
    · rintro ⟨j, hj, hjM⟩
      exact ⟨j, hj, hjM⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_iterate_mem hθ hM j

/-- The value `D ω j` at the first return index, cut off to the marks having a later mark, is measurable. -/
lemma measurable_nextMarkValue [MeasurableSpace Ω] {θ : Ω → Ω} (hθ : Measurable θ) {M : Set Ω}
    (hM : MeasurableSet M) (D : Ω → ℕ → ℝ) (hD : ∀ j : ℕ, Measurable fun ω => D ω j) :
    Measurable
      ((M ∩ {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}.Nonempty}).indicator
        (fun ω => D ω (sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}))) := by
  have hg : Measurable fun ω => D ω (sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ M}) :=
    (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => D p.1 p.2) fun j => hD j).comp
      (measurable_id.prodMk (measurable_sInf_return hθ hM))
  exact hg.indicator (hM.inter (measurableSet_return_nonempty hθ hM))

/-- If `j` is a mark and `i < j`, then `j - i` is a later mark of `θ^[i] ω`. -/
lemma sub_mem_return {θ : Ω → Ω} {M : Set Ω} {ω : Ω} {i j : ℕ} (hij : i < j) (hj : θ^[j] ω ∈ M) :
    j - i ∈ {k : ℕ | 0 < k ∧ θ^[k] (θ^[i] ω) ∈ M} := by
  refine ⟨by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact hj

/-- For consecutive marks `i < j` along `ω`, the first return index of `θ^[i] ω` is `j - i`. -/
lemma sInf_return_of_consecutive {θ : Ω → Ω} {M : Set Ω} {ω : Ω} {i j : ℕ} (hij : i < j)
    (hj : θ^[j] ω ∈ M) (hno : ∀ m, i < m → m < j → θ^[m] ω ∉ M) :
    sInf {k : ℕ | 0 < k ∧ θ^[k] (θ^[i] ω) ∈ M} = j - i := by
  have hmem := sub_mem_return (θ := θ) (M := M) hij hj
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro k ⟨hk0, hk⟩
  by_contra hlt
  rw [← Function.iterate_add_apply] at hk
  exact hno (k + i) (by omega) (by omega) hk

end AhlbergHoffman.Ordinary.ExpectedNextMarkExcessAux
