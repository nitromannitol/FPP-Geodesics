/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Bigeo.Part1.RayCodeAux
public import AhlbergHoffman.Bigeo.Part1.PeierlsCountAux

/-!
# Helpers: general lemmas for the Borel selection of a level witness

Part III, Section 2. Rays from a site are coded by their steps in `Fin 4`
(`Bigeo.Part1.stepPath`). This file contains the topic-free ingredients of the selection:

* `𝓕`-closedness of families whose conditions depend on finitely many letters
  (`levelWit_isFClosed_of_finiteDep`) and the corresponding closed sets of sequences;
* measurability of least selectors over `ℕ` and gluing of countably many measurable maps;
* the step code of a finite walk and the finiteness of the set of terminals reachable in few steps;
* a pigeonhole principle along a filter.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.Bigeo (IsFClosed)
open AhlbergHoffman.Bigeo.Part1 (stepPath stepPath_congr exists_stepPath_eq adj_stepPath)

/-! ### Words and finite dependence -/

/-- Pad a word of length `N` by the letter `0` to a sequence. -/
@[expose] def levelWitExt (N : ℕ) (u : Fin N → Fin 4) : ℕ → Fin 4 :=
  fun n => if h : n < N then u ⟨n, h⟩ else 0

theorem levelWitExt_prefix (N : ℕ) (ξ : ℕ → Fin 4) {n : ℕ} (hn : n < N) :
    levelWitExt N (fun i : Fin N => ξ i) n = ξ n := by
  simp [levelWitExt, hn]

/-- A family `{ξ | C ξ x}` whose condition depends on only the first `N` letters of `ξ`, and is
measurable in `x` for each `ξ`, is `𝓕`-closed. -/
theorem levelWit_isFClosed_of_finiteDep {X : Type*} [MeasurableSpace X]
    (C : (ℕ → Fin 4) → X → Prop) (N : ℕ)
    (hdep : ∀ ξ η : ℕ → Fin 4, (∀ n < N, ξ n = η n) → ∀ x, C ξ x ↔ C η x)
    (hmeas : ∀ ξ, MeasurableSet {x | C ξ x}) :
    IsFClosed (fun x => {ξ | C ξ x}) := by
  classical
  refine ⟨fun k u => if N ≤ k + 1 then {x | C (levelWitExt (k + 1) u) x} else Set.univ,
    fun k u => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · exact hmeas _
    · exact MeasurableSet.univ
  · ext ξ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h k
      split_ifs with hk
      · exact (hdep ξ _ (fun n hn => (levelWitExt_prefix (k + 1) ξ (by omega)).symm) x).1 h
      · exact Set.mem_univ _
    · intro h
      have := h N
      have hN : N ≤ N + 1 := by omega
      simp only [hN, ↓reduceIte, Set.mem_ofPred_eq] at this
      exact (hdep ξ _ (fun n hn => (levelWitExt_prefix (N + 1) ξ (by omega)).symm) x).2 this

/-- A set of sequences depending on only the first `N` letters is closed. -/
theorem levelWit_isClosed_of_finiteDep (P : (ℕ → Fin 4) → Prop) (N : ℕ)
    (hdep : ∀ ξ η : ℕ → Fin 4, (∀ n < N, ξ n = η n) → (P ξ ↔ P η)) :
    IsClosed {ξ : ℕ → Fin 4 | P ξ} := by
  have hc : Continuous (fun ξ : ℕ → Fin 4 => fun i : Fin N => ξ i) :=
    continuous_pi fun i => continuous_apply _
  have h : {ξ : ℕ → Fin 4 | P ξ} =
      (fun ξ : ℕ → Fin 4 => fun i : Fin N => ξ i) ⁻¹' {u : Fin N → Fin 4 | P (levelWitExt N u)} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact hdep ξ _ fun n hn => (levelWitExt_prefix N ξ hn).symm
  rw [h]
  exact (isClosed_discrete _).preimage hc

theorem levelWit_isFClosed_inter {X : Type*} [MeasurableSpace X] {F G : X → Set (ℕ → Fin 4)}
    (hF : IsFClosed F) (hG : IsFClosed G) : IsFClosed (fun x => F x ∩ G x) := by
  obtain ⟨E, hE, hFE⟩ := hF
  obtain ⟨E', hE', hGE⟩ := hG
  refine ⟨fun k u => E k u ∩ E' k u, fun k u => (hE k u).inter (hE' k u), fun x => ?_⟩
  ext ξ
  simp only [hFE, hGE, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_and]

/-! ### Measurability of selectors -/

/-- The least index satisfying a measurable family of conditions is a measurable function
(with value `0` when there is none). -/
theorem levelWit_measurable_sInf {X : Type*} [MeasurableSpace X] (Q : X → ℕ → Prop)
    (hQ : ∀ n, MeasurableSet {x | Q x n}) : Measurable fun x => sInf {n | Q x n} := by
  classical
  refine measurable_to_countable' fun m => ?_
  have h : (fun x => sInf {n | Q x n}) ⁻¹' {m} =
      ({x | Q x m} ∩ ⋂ j ∈ Finset.range m, {x | ¬ Q x j}) ∪
        ({x | ∀ j, ¬ Q x j} ∩ {_x | m = 0}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hx
      by_cases hne : ({n | Q x n} : Set ℕ).Nonempty
      · left
        have hmem : sInf {n | Q x n} ∈ {n | Q x n} := Nat.sInf_mem hne
        refine ⟨hx ▸ hmem, fun j hj => ?_⟩
        exact Nat.notMem_of_lt_sInf (hx ▸ hj)
      · right
        rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨fun j hj => ?_, ?_⟩
        · have : j ∈ ({n | Q x n} : Set ℕ) := hj
          rw [hne] at this
          exact this
        · rw [hne, Nat.sInf_empty] at hx
          exact hx.symm
    · rintro (⟨hm, hj⟩ | ⟨hall, hm0⟩)
      · refine le_antisymm (Nat.sInf_le hm) ?_
        by_contra hlt
        push Not at hlt
        have hne : ({n | Q x n} : Set ℕ).Nonempty := ⟨m, hm⟩
        exact hj _ hlt (Nat.sInf_mem hne)
      · have : ({n | Q x n} : Set ℕ) = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact hall n
        rw [this, Nat.sInf_empty, hm0]
  rw [h]
  refine (hQ m).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hQ j).compl) |>.union ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have : {x : X | ∀ j, ¬ Q x j} = ⋂ j, {x | Q x j}ᶜ := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun j => (hQ j).compl

/-- Gluing countably many measurable maps along a countably valued measurable index. -/
theorem levelWit_measurable_glue {X Y β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] (ψ : X → β)
    (hψ : Measurable ψ) (f : β → X → Y) (hf : ∀ b, Measurable (f b)) :
    Measurable fun x => f (ψ x) x :=
  (measurable_from_prod_countable_left (f := fun p : X × β => f p.2 p.1) fun b => hf b).comp
    (measurable_id.prodMk hψ)

/-! ### Step codes of walks -/

/-- Every walk from `a` is coded by an infinite word whose step path follows it. -/
theorem levelWit_exists_stepPath_walk {a z : ℤ × ℤ} (p : grid.Walk a z) :
    ∃ ξ : ℕ → Fin 4, ∀ l ≤ p.length, stepPath a ξ l = p.getVert l := by
  classical
  have h : ∀ l : ℕ, ∃ i : Fin 4, l < p.length →
      p.getVert (l + 1) = p.getVert l + Planar.unitVec i := by
    intro l
    by_cases hl : l < p.length
    · have hadj : ∀ x y : ℤ × ℤ, grid.Adj x y → ∃ i : Fin 4, y = x + Planar.unitVec i :=
        fun x y hxy => by
          rw [Glue.grid_eq_squareLattice, Planar.adj_iff_exists_unitVec] at hxy
          exact hxy
      obtain ⟨i, hi⟩ := hadj _ _ (p.adj_getVert_succ hl)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose ξ hξ using h
  refine ⟨ξ, fun l => ?_⟩
  induction l with
  | zero => intro _; simp [stepPath]
  | succ l ih =>
    intro hl
    rw [stepPath, ih (by omega), ← hξ l (by omega)]

/-- A terminal outside the box of radius `m` about `a` is reached only by walks of length `> m`. -/
theorem levelWit_lt_length_of_not_mem_box {a z : ℤ × ℤ} (m : ℕ)
    (hz : z ∉ AhlbergHoffman.Bigeo.Part1.peierlsBox a m) (p : grid.Walk a z) : m < p.length := by
  by_contra hle
  push Not at hle
  apply hz
  have := AhlbergHoffman.Bigeo.Part1.mem_peierlsBox_of_walk p
  simp only [AhlbergHoffman.Bigeo.Part1.peierlsBox, Finset.mem_Icc, Prod.le_def] at this ⊢
  omega

/-! ### Pigeonhole along a filter -/

/-- If a property holds frequently along a filter, then so does its restriction to some fibre of
a map into a finite type. -/
theorem levelWit_frequently_fiber {α β : Type*} [Finite β] {f : Filter α} {P : α → Prop}
    (φ : α → β) (hP : ∃ᶠ x in f, P x) : ∃ b : β, ∃ᶠ x in f, P x ∧ φ x = b := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ b : β, ∀ᶠ x in f, ¬ (P x ∧ φ x = b) := fun b =>
    (hcon b).mono fun x hx hPx => hx hPx.1 hPx.2
  have := Filter.eventually_all.2 hall
  obtain ⟨x, hx, hPx⟩ := (hP.and_eventually this).exists
  exact hPx (φ x) ⟨hx, rfl⟩

end AhlbergHoffman.A2.Prescribed
