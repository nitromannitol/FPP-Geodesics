/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Measurable selection from closed sets of finite-alphabet sequences -/

@[expose] public section

open MeasureTheory Set Topology Filter

namespace AhlbergHoffman.A2.PartC.RootedGapAux

private def hasExtension {A X : Type*} (R : X → (ℕ → A) → Prop) (x : X)
    {n : ℕ} (w : Fin n → A) : Prop :=
  ∃ c, R x c ∧ ∀ i : Fin n, c i.val = w i

private theorem isClosed_hasExtension {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [DiscreteTopology A]
    [TopologicalSpace X] (R : X → (ℕ → A) → Prop)
    (hR : IsClosed {p : X × (ℕ → A) | R p.1 p.2})
    {n : ℕ} (w : Fin n → A) : IsClosed {x | hasExtension R x w} := by
  let : CompactSpace (ℕ → A) := Pi.compactSpace
  let C : Set (X × (ℕ → A)) := {p | ∀ i : Fin n, p.2 i.val = w i}
  have hC : IsClosed C := by
    rw [show C = ⋂ i : Fin n, {p : X × (ℕ → A) | p.2 i.val = w i} by
      ext p
      simp [C]]
    exact isClosed_iInter fun i => by
      change IsClosed (((fun p : X × (ℕ → A) => p.2 i.val) ⁻¹' {w i}))
      exact IsClosed.preimage ((continuous_apply i.val).comp continuous_snd)
        (isClosed_discrete {w i})
  have hproj : IsClosed (Prod.fst '' ({p : X × (ℕ → A) | R p.1 p.2} ∩ C)) :=
    (isClosedMap_fst_of_compactSpace (X := X) (Y := ℕ → A)) _ (hR.inter hC)
  have heq : Prod.fst '' ({p : X × (ℕ → A) | R p.1 p.2} ∩ C) =
      {x | hasExtension R x w} := by
    ext x
    constructor
    · rintro ⟨⟨x', c⟩, ⟨hRc, hC⟩, rfl⟩
      exact ⟨c, hRc, hC⟩
    · rintro ⟨c, hRc, hC⟩
      exact ⟨(x, c), ⟨hRc, hC⟩, rfl⟩
  rw [← heq]
  exact hproj

private def appendWord {A : Type*} {n : ℕ} (w : Fin n → A) (d : A) : Fin (n + 1) → A :=
  Fin.snoc w d

private noncomputable def chooseDigit {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (x : X) {n : ℕ} (w : Fin n → A) : A := by
  classical
  let E : A → Prop := fun d => hasExtension R x (appendWord w d)
  exact if h : ∃ d, E d then
    (Finset.univ.filter E).min' (by
      rcases h with ⟨d, hd⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩)
  else 0

private theorem chooseDigit_spec {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (x : X) {n : ℕ} (w : Fin n → A)
    (h : ∃ d, hasExtension R x (appendWord w d)) :
    hasExtension R x (appendWord w (chooseDigit R x w)) ∧
      ∀ d, hasExtension R x (appendWord w d) → chooseDigit R x w ≤ d := by
  classical
  unfold chooseDigit
  rw [dite_eq_left h]
  let s := Finset.univ.filter fun d => hasExtension R x (appendWord w d)
  have hs : s.Nonempty := by
    rcases h with ⟨d, hd⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  constructor
  · have hm := Finset.min'_mem s hs
    simpa [s] using (Finset.mem_filter.mp hm).2
  · intro d hd
    exact Finset.min'_le s d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)

private noncomputable def selectedPrefix {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) : (n : ℕ) → X → Fin n → A
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
      Fin.snoc (selectedPrefix R n x)
        (chooseDigit R x (selectedPrefix R n x))

private theorem selectedPrefix_hasExtension {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (hR : ∀ x, ∃ c, R x c) (x : X) (n : ℕ) :
    hasExtension R x (selectedPrefix R n x) := by
  induction n with
  | zero =>
      rcases hR x with ⟨c, hc⟩
      exact ⟨c, hc, fun i => Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨c, hc, hprefix⟩ := ih
      have hex : ∃ d, hasExtension R x (appendWord (selectedPrefix R n x) d) := by
        refine ⟨c n, c, hc, ?_⟩
        intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa [appendWord, Fin.snoc_castSucc] using hprefix j
        · simp [appendWord, Fin.snoc_last]
      exact (chooseDigit_spec R x (selectedPrefix R n x) hex).1

private theorem measurable_chooseDigitOnExtensions {A X : Type*} [Fintype A]
    [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableEq A] [LinearOrder A] [Zero A] [Countable A]
    [MeasurableSingletonClass A] (R : X → (ℕ → A) → Prop)
    (hExt : ∀ {n : ℕ} (w : Fin n → A), MeasurableSet {x | hasExtension R x w})
    {n : ℕ} (w : X → Fin n → A) (hw : Measurable w)
    (hW : ∀ x, hasExtension R x (w x)) :
    Measurable fun x => chooseDigit R x (w x) := by
  classical
  apply measurable_to_countable'
  intro d
  change MeasurableSet {x | chooseDigit R x (w x) = d}
  have hfiber (v : Fin n → A) : MeasurableSet {x |
      hasExtension R x v ∧ chooseDigit R x v = d} := by
    have hset : {x | hasExtension R x v ∧ chooseDigit R x v = d} =
        {x | hasExtension R x v} ∩
          ({x | hasExtension R x (appendWord v d)} ∩
            ⋂ e : A, {x | e < d → ¬ hasExtension R x (appendWord v e)}) := by
      ext x
      by_cases hprev : hasExtension R x v
      · have hex : ∃ e, hasExtension R x (appendWord v e) := by
          obtain ⟨c, hc, hp⟩ := hprev
          exact ⟨c n, c, hc, by
            intro i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · simpa [appendWord, Fin.snoc_castSucc] using hp j
            · simp [appendWord, Fin.snoc_last]⟩
        have hs := chooseDigit_spec R x v hex
        constructor
        · rintro ⟨hp, hd⟩
          subst d
          exact ⟨hprev, hs.1, Set.mem_iInter.mpr fun e => by
            intro he he'
            exact not_le_of_gt he (hs.2 e he')⟩
        · rintro ⟨hp, hd, horder⟩
          have hce : d ≤ chooseDigit R x v := by
            by_contra hnot
            exact (Set.mem_iInter.mp horder) (chooseDigit R x v)
              (lt_of_not_ge hnot) hs.1
          have hEq : chooseDigit R x v = d := le_antisymm (hs.2 d hd) hce
          subst d
          exact ⟨hprev, rfl⟩
      · simp [hprev]
    rw [hset]
    have hOrder : MeasurableSet (⋂ e : A, {x |
        e < d → ¬ hasExtension R x (appendWord v e)}) := by
      apply MeasurableSet.iInter
      intro e
      by_cases he : e < d
      · simpa [he, Set.compl_ofPred] using (hExt (appendWord v e)).compl
      · simp [he]
    exact (hExt v).inter ((hExt (appendWord v d)).inter hOrder)
  have heq : {x | chooseDigit R x (w x) = d} =
      ⋃ v : Fin n → A, {x | w x = v} ∩
        {x | hasExtension R x v ∧ chooseDigit R x v = d} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hd
      exact ⟨w x, rfl, hW x, hd⟩
    · rintro ⟨v, rfl, -, hd⟩
      exact hd
  rw [heq]
  exact MeasurableSet.iUnion fun v =>
    (measurableSet_eq_fun hw measurable_const).inter (hfiber v)

private theorem measurable_selectedPrefix {A X : Type*} [Fintype A] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableEq A] [LinearOrder A] [Zero A] [Countable A]
    [MeasurableSingletonClass A] (R : X → (ℕ → A) → Prop)
    (hExt : ∀ {n : ℕ} (w : Fin n → A), MeasurableSet {x | hasExtension R x w})
    (hR : ∀ x, ∃ c, R x c) (n : ℕ) :
    Measurable fun x => selectedPrefix R n x := by
  induction n with
  | zero =>
      rw [measurable_pi_iff]
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      rw [measurable_pi_iff]
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have heq : (fun x => selectedPrefix R (n + 1) x j.castSucc) =
            (fun x => selectedPrefix R n x j) := by
          funext x
          simp [selectedPrefix, Fin.snoc_castSucc]
        rw [heq]
        exact (measurable_pi_apply j).comp ih
      · simpa [selectedPrefix, Fin.snoc_last] using
          (measurable_chooseDigitOnExtensions R hExt (selectedPrefix R n) ih
            (fun x => selectedPrefix_hasExtension R hR x n))

private noncomputable def selectedCode {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (x : X) : ℕ → A :=
  fun k => selectedPrefix R (k + 1) x (Fin.last k)

private theorem selectedCode_prefix {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (x : X) (n : ℕ) :
    ∀ i : Fin n, selectedCode R x i = selectedPrefix R n x i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [selectedCode, selectedPrefix, Fin.snoc_castSucc] using ih j
      · rfl

private theorem selectedCode_mem {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] (R : X → (ℕ → A) → Prop)
    (hRclosed : IsClosed {p : X × (ℕ → A) | R p.1 p.2})
    (hR : ∀ x, ∃ c, R x c) (x : X) : R x (selectedCode R x) := by
  classical
  let c : ℕ → (ℕ → A) := fun n => Classical.choose (selectedPrefix_hasExtension R hR x n)
  have hc : ∀ n, R x (c n) ∧ ∀ i : Fin n, c n i.val = selectedPrefix R n x i := by
    intro n
    exact Classical.choose_spec (selectedPrefix_hasExtension R hR x n)
  have hconv : Tendsto c atTop (𝓝 (selectedCode R x)) := by
    rw [tendsto_pi_nhds]
    intro k
    have hev : ∀ᶠ n : ℕ in atTop, c n k = selectedCode R x k :=
      eventually_atTop.2 ⟨k + 1, fun n hn => by
        calc
          c n k = selectedPrefix R n x ⟨k, by omega⟩ := (hc n).2 ⟨k, by omega⟩
          _ = selectedCode R x k := (selectedCode_prefix R x n ⟨k, by omega⟩).symm⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hClosedX : IsClosed {d : ℕ → A | R x d} := by
    have heq : {d : ℕ → A | R x d} = (fun d : ℕ → A => (x, d)) ⁻¹'
        {p : X × (ℕ → A) | R p.1 p.2} := rfl
    rw [heq]
    exact IsClosed.preimage (continuous_const.prodMk continuous_id) hRclosed
  exact hClosedX.mem_of_tendsto hconv (Filter.Eventually.of_forall fun n => (hc n).1)

private theorem selectedCode_first_le {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    (R : X → (ℕ → A) → Prop) (x : X) {c : ℕ → A} (hc : R x c) :
    selectedCode R x 0 ≤ c 0 := by
  have hprefix : hasExtension R x (appendWord (fun i : Fin 0 => Fin.elim0 i) (c 0)) := by
    refine ⟨c, hc, ?_⟩
    intro i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      simp
    subst i
    simp [appendWord, Fin.snoc]
  have hmin := (chooseDigit_spec R x (fun i : Fin 0 => Fin.elim0 i) ⟨c 0, hprefix⟩).2
    (c 0) hprefix
  simpa [selectedCode, selectedPrefix, Fin.snoc] using hmin

private theorem measurable_selectedCode {A X : Type*} [Fintype A] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableEq A] [LinearOrder A] [Zero A] [Countable A]
    [MeasurableSingletonClass A] (R : X → (ℕ → A) → Prop)
    (hExt : ∀ {n : ℕ} (w : Fin n → A), MeasurableSet {x | hasExtension R x w})
    (hR : ∀ x, ∃ c, R x c) : ∀ k, Measurable fun x => selectedCode R x k := by
  intro k
  unfold selectedCode
  exact (measurable_pi_apply (Fin.last k)).comp
    (measurable_selectedPrefix R hExt hR (k + 1))

/-- A closed relation to a compact code space admits a choice whose every coordinate is measurable. -/
theorem exists_measurable_closedChoice {A X : Type*} [Fintype A] [LinearOrder A] [Zero A]
    [TopologicalSpace A] [CompactSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableEq A] [Countable A] [MeasurableSingletonClass A]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : X → (ℕ → A) → Prop)
    (hRclosed : IsClosed {p : X × (ℕ → A) | R p.1 p.2})
    (hR : ∀ x, ∃ c, R x c) :
    ∃ f : X → (ℕ → A), (∀ k, Measurable fun x => f x k) ∧
      (∀ x c, R x c → f x 0 ≤ c 0) ∧ ∀ x, R x (f x) := by
  let : CompactSpace (ℕ → A) := Pi.compactSpace
  have hExt : ∀ {n : ℕ} (w : Fin n → A), MeasurableSet {x | hasExtension R x w} := by
    intro n w
    exact (isClosed_hasExtension R hRclosed w).measurableSet
  refine ⟨selectedCode R, measurable_selectedCode R hExt hR, ?_, ?_⟩
  · intro x c hc
    exact selectedCode_first_le R x hc
  intro x
  exact selectedCode_mem R hRclosed hR x

end AhlbergHoffman.A2.PartC.RootedGapAux
