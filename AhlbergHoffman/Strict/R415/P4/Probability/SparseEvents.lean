/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SparseListCounting
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic

/-! # The sparse-list union bound under mutual independence -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω]

def markedCount (I : GridSite → Ω → Bool) (l : List GridSite) (ω : Ω) : ℕ :=
  (l.filter (fun z => I z ω)).length

def maximumMarkedCount (I : GridSite → Ω → Bool) (S : Finset (List GridSite)) (ω : Ω) : ℕ :=
  S.sup (fun l => markedCount I l ω)

def markedSublists (S : Finset (List GridSite)) (m : ℕ) : Finset (List GridSite) :=
  S.biUnion (fun l => (l.sublistsLen m).toFinset)

theorem mem_markedSublists {S : Finset (List GridSite)} {m : ℕ} {l : List GridSite} :
    l ∈ markedSublists S m ↔ ∃ l' ∈ S, List.Sublist l l' ∧ l.length = m := by
  constructor
  · intro h
    obtain ⟨l', hl', hmem⟩ := Finset.mem_biUnion.1 h
    exact ⟨l', hl', List.mem_sublistsLen.1 (List.mem_toFinset.1 hmem)⟩
  · rintro ⟨l', hl', hsub, hlen⟩
    exact Finset.mem_biUnion.2 ⟨l', hl', List.mem_toFinset.2 (List.mem_sublistsLen.2 ⟨hsub, hlen⟩)⟩

omit [MeasurableSpace Ω] in
theorem maximumMarkedCount_event_subset (I : GridSite → Ω → Bool)
    (S : Finset (List GridSite)) {m : ℕ} (hm : 0 < m) :
    {ω | m ≤ maximumMarkedCount I S ω} ⊆
      ⋃ l ∈ markedSublists S m, {ω | ∀ z ∈ l, I z ω = true} := by
  intro ω hω
  obtain ⟨l, hl, hcount⟩ := (Finset.le_sup_iff hm).1 hω
  let u := (l.filter (fun z => I z ω)).take m
  have hsub : List.Sublist u l :=
    (List.take_sublist _ _).trans (List.filter_sublist)
  have hlen : u.length = m := by
    rw [List.length_take, min_eq_left]
    exact hcount
  refine mem_iUnion₂.2 ⟨u, mem_markedSublists.2 ⟨l, hl, hsub, hlen⟩, ?_⟩
  intro z hz
  exact (List.mem_filter.1 (List.mem_of_mem_take hz)).2

theorem measure_all_marked_le (Q : Measure Ω) (I : GridSite → Ω → Bool)
    (hind : iIndepFun I Q) (l : List GridSite) (hnd : l.Nodup) {p : ℝ≥0∞}
    (hp : ∀ z, Q {ω | I z ω = true} ≤ p) :
    Q {ω | ∀ z ∈ l, I z ω = true} ≤ p ^ l.length := by
  have hi := hind.precomp (g := l.get) hnd.injective_get
  have heq : {ω | ∀ z ∈ l, I z ω = true} =
      ⋂ i ∈ (univ : Finset (Fin l.length)), I (l.get i) ⁻¹' {true} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h i
      exact h _ (List.get_mem _ _)
    · intro h z hz
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hz
      exact h i
  rw [heq, hi.measure_inter_preimage_eq_mul univ (fun _ _ => measurableSet_singleton true)]
  calc ∏ i : Fin l.length, Q (I (l.get i) ⁻¹' {true}) ≤ ∏ _ : Fin l.length, p :=
      prod_le_prod (fun i _ => hp (l.get i))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem sparse_list_union_bound (Q : Measure Ω) (I : GridSite → Ω → Bool)
    (hind : iIndepFun I Q) (S : Finset (List GridSite)) {L m : ℕ}
    (hnd : ∀ l ∈ S, l.Nodup) (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L)
    (hm : 0 < m) (hmL : m ≤ L + 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) :
    Q {ω | m ≤ maximumMarkedCount I S ω} ≤
      ENNReal.ofReal ((3 * Real.exp 1 * (L + 1 : ℕ) / m) ^ (2 * m) * p ^ m) := by
  let A := markedSublists S m
  have hlength (l) (hl : l ∈ A) : l.length = m := (mem_markedSublists.1 hl).choose_spec.2.2
  have hcostA (l) (hl : l ∈ A) : siteVisitLength 0 l ≤ L := by
    obtain ⟨l', hl', hsub, _⟩ := mem_markedSublists.1 hl
    exact (siteVisitLength_sublist hsub 0).trans (hcost l' hl')
  have hndA (l) (hl : l ∈ A) : l.Nodup := by
    obtain ⟨l', hl', hsub, _⟩ := mem_markedSublists.1 hl
    exact (hnd l' hl').sublist hsub
  have hcard := site_list_card_le hm hmL A hlength hcostA
  calc Q {ω | m ≤ maximumMarkedCount I S ω}
      ≤ Q (⋃ l ∈ A, {ω | ∀ z ∈ l, I z ω = true}) :=
        measure_mono (maximumMarkedCount_event_subset I S hm)
    _ ≤ ∑ l ∈ A, Q {ω | ∀ z ∈ l, I z ω = true} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ A, ENNReal.ofReal p ^ m := by
      apply sum_le_sum
      intro l hl
      simpa only [hlength l hl] using measure_all_marked_le Q I hind l (hndA l hl) hp
    _ = (A.card : ℝ≥0∞) * ENNReal.ofReal p ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp0]
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard

end AhlbergHoffman.Strict.R415.P4
