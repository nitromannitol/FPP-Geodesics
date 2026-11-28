/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockMeasurableAux

/-!
# Helpers: the Borel selection of a witness of `lem:oneblock`

Part IV, Section 2.1. For each endpoint `m` the codes of lines through `o` with
the prescription, the old block tests and the block test of level `M` on `q^σ[k, m]` form an
`𝓕`-closed family; the first feasible `m ≥ k` is a Borel function of `ω`, and the lexicographically least
code of the family of that `m` is a Borel function of `ω`, with each coordinate of the decoded line a finite
function of finitely many letters.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-! ### Borel least element of a countable family of events -/

/-- The least index of a measurable family of predicates is measurable. -/
theorem oneblockWit_measurable_sInf {X : Type*} [MeasurableSpace X] (Q : X → ℕ → Prop)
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
theorem oneblockWit_measurable_glue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ψ : X → ℕ) (hψ : Measurable ψ) (f : ℕ → X → Y) (hf : ∀ b, Measurable (f b)) :
    Measurable fun x => f (ψ x) x :=
  (measurable_from_prod_countable_left (f := fun p : X × ℕ => f p.2 p.1) fun b => hf b).comp
    (measurable_id.prodMk hψ)

/-! ### Measurable selection of a code -/

/-- A measurable selection of an element of every nonempty set of an `𝓕`-closed family of codes. -/
theorem oneblockWit_exists_measurable_sel {X : Type*} [MeasurableSpace X]
    {F : X → Set (ℕ → Fin 4 × Fin 4)} (hF : AhlbergHoffman.Bigeo.IsFClosed F) :
    ∃ ξ : X → ℕ → Fin 4 × Fin 4, (∀ n, Measurable fun x => ξ x n) ∧
      ∀ x, (F x).Nonempty → ξ x ∈ F x := by
  let _ : LinearOrder (Fin 4 × Fin 4) :=
    LinearOrder.lift' (finProdFinEquiv : Fin 4 × Fin 4 → Fin (4 * 4)) finProdFinEquiv.injective
  obtain ⟨ξ, hm, hx⟩ := AhlbergHoffman.Bigeo.Part1.exists_measurable_lexLeast_sel hF
  exact ⟨ξ, hm, fun x hx' => (hx x hx').1⟩

/-! ### Measurability of a decoded line -/

/-- A line decoded from a measurable code is measurable at every index. -/
theorem oneblockWit_measurable_decode {X : Type*} [MeasurableSpace X] (o : ℤ × ℤ)
    (ξ : X → ℕ → Fin 4 × Fin 4) (hξ : ∀ n, Measurable fun x => ξ x n) (j : ℤ) :
    Measurable fun x => AhlbergHoffman.Bigeo.Part2.decode o (ξ x) j := by
  have hu : Measurable fun x (i : Fin (j.natAbs + 1)) => ξ x i :=
    measurable_pi_iff.2 fun i => hξ i
  have hfun : (fun x => AhlbergHoffman.Bigeo.Part2.decode o (ξ x) j) =
      (fun u : Fin (j.natAbs + 1) → Fin 4 × Fin 4 =>
        AhlbergHoffman.Bigeo.Part2.decode o (AhlbergHoffman.Bigeo.Part2.extWord j.natAbs u) j) ∘
        (fun x (i : Fin (j.natAbs + 1)) => ξ x i) := by
    funext x
    refine AhlbergHoffman.Bigeo.Part2.decode_congr o (k := j.natAbs) (fun n hn => ?_)
      (by omega) (by omega)
    simp [AhlbergHoffman.Bigeo.Part2.extWord, hn]
  rw [hfun]
  exact (measurable_of_countable _).comp hu

/-! ### The family of codes of a witness at a fixed endpoint -/

/-- The codes of lines through `o` through the prescribed vertices `S` passing the block tests `Ts`. -/
def oneblockWitFam (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Ts : List (ℤ × ℤ × ℝ)) (ω : Config) :
    Set (ℕ → Fin 4 × Fin 4) :=
  (AhlbergHoffman.Bigeo.Part2.codeSet o ω ∩
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ c ∈ S, AhlbergHoffman.Bigeo.Part2.decode o ξ c.1 = c.2}) ∩
    {ξ : ℕ → Fin 4 × Fin 4 | ∀ t ∈ Ts, BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
      (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t.1 t.2.1 t.2.2}

theorem oneblockWit_isFClosed_fam (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Ts : List (ℤ × ℤ × ℝ)) :
    AhlbergHoffman.Bigeo.IsFClosed (oneblockWitFam o S Ts) :=
  oneblockMeas_isFClosed_inter
    (oneblockMeas_isFClosed_inter (AhlbergHoffman.Bigeo.Part2.isFClosed_codeSet o)
      (oneblockMeas_isFClosed_prescribed o S)) (oneblockMeas_isFClosed_blockTests o Ts)

theorem oneblockWit_measurableSet_nonempty (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ)))
    (Ts : List (ℤ × ℤ × ℝ)) :
    MeasurableSet {ω : Config | (oneblockWitFam o S Ts ω).Nonempty} :=
  AhlbergHoffman.Bigeo.Part1.measurableSet_nonempty_of_isFClosed (oneblockWit_isFClosed_fam o S Ts)

/-- A code in the family gives a line with the prescription and the block tests. -/
theorem oneblockWit_spec_of_mem {o : ℤ × ℤ} {S : Finset (ℤ × (ℤ × ℤ))} {Ts : List (ℤ × ℤ × ℝ)}
    {ω : Config} {ξ : ℕ → Fin 4 × Fin 4} (h : ξ ∈ oneblockWitFam o S Ts ω) :
    AhlbergHoffman.Bigeo.Part2.decode o ξ 0 = o ∧
      Function.Injective (AhlbergHoffman.Bigeo.Part2.decode o ξ) ∧
      IsBigeodesic ω (AhlbergHoffman.Bigeo.Part2.decode o ξ) ∧
      (∀ c ∈ S, AhlbergHoffman.Bigeo.Part2.decode o ξ c.1 = c.2) ∧
      ∀ t ∈ Ts, BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
        (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t.1 t.2.1 t.2.2 := by
  obtain ⟨⟨⟨hinj, hg⟩, hS⟩, hT⟩ := h
  exact ⟨AhlbergHoffman.Bigeo.Part2.decode_zero o ξ, hinj, hg, hS, hT⟩

/-- A line with the prescription and the block tests has a code in the family. -/
theorem oneblockWit_mem_of_spec {o : ℤ × ℤ} {S : Finset (ℤ × (ℤ × ℤ))} {Ts : List (ℤ × ℤ × ℝ)}
    {ω : Config} {q : ℤ → ℤ × ℤ} (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (h0 : q 0 = o)
    (hinj : Function.Injective q) (hg : IsBigeodesic ω q) (hS : ∀ c ∈ S, q c.1 = c.2)
    (hT : ∀ t ∈ Ts, BlockTest ω q hq t.1 t.2.1 t.2.2) :
    (oneblockWitFam o S Ts ω).Nonempty := by
  obtain ⟨ξ, hξ⟩ := AhlbergHoffman.Bigeo.Part2.exists_code hq
  rw [h0] at hξ
  subst hξ
  exact ⟨ξ, ⟨⟨hinj, hg⟩, hS⟩, hT⟩

end AhlbergHoffman.A2.EndBoundary
