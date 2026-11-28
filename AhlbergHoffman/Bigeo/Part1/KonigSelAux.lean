/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.KonigProjAux

/-!
# König helpers: cylinder slices and the measurable lexicographically least selection

The slice of an `𝓕`-closed family by a cylinder is
`𝓕`-closed, and the lexicographically least element of `F x` is selected measurably in `x`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

/-- The slice of an `𝓕`-closed family by a cylinder `[u]` is `𝓕`-closed (a step of the lexicographic
selection). -/
theorem isFClosed_inter_cylinder {X A : Type*} [MeasurableSpace X] {F : X → Set (ℕ → A)} (hF : IsFClosed F)
    (j : ℕ) (u : Fin j → A) : IsFClosed (fun x => F x ∩ {ξ | ∀ i : Fin j, ξ i = u i}) := by
  classical
  obtain ⟨E, hE, hFE⟩ := hF
  refine ⟨fun k w => if ∀ i : Fin (k + 1), ∀ h : (i : ℕ) < j, w i = u ⟨i, h⟩ then E k w else ∅,
    fun k w => ?_, fun x => ?_⟩
  · by_cases h : ∀ i : Fin (k + 1), ∀ h : (i : ℕ) < j, w i = u ⟨i, h⟩
    · dsimp only; split_ifs; exact hE k w
    · dsimp only; split_ifs; exact MeasurableSet.empty
  · ext ξ
    simp only [hFE, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ k
      have : ∀ i : Fin (k + 1), ∀ h : (i : ℕ) < j, ξ i = u ⟨i, h⟩ := fun i h => h2 ⟨i, h⟩
      split_ifs
      exact h1 k
    · intro h
      refine ⟨fun k => ?_, fun i => ?_⟩
      · have := h k
        by_cases hc : ∀ i : Fin (k + 1), ∀ h : (i : ℕ) < j, ξ i = u ⟨i, h⟩
        · split_ifs at this; exact this
        · split_ifs at this; exact absurd this (Set.notMem_empty _)
      · have := h (max j i)
        by_cases hc : ∀ i' : Fin (max j i + 1), ∀ h : (i' : ℕ) < j, ξ i' = u ⟨i', h⟩
        · exact hc ⟨i, by have := i.2; omega⟩ i.2
        · split_ifs at this; exact absurd this (Set.notMem_empty _)

/-- Least element of a decidable-free predicate on a finite linear order, with default `a0`. -/
noncomputable def pickLeast {A : Type*} [LinearOrder A] [Finite A] (a0 : A) (P : A → Prop) : A :=
  haveI := Classical.propDecidable
  if h : ∃ a, P a then (wellFounded_lt : WellFounded ((· < ·) : A → A → Prop)).min {a | P a} h else a0

theorem pickLeast_spec {A : Type*} [LinearOrder A] [Finite A] (a0 : A) (P : A → Prop)
    (h : ∃ a, P a) : P (pickLeast a0 P) ∧ ∀ b, P b → pickLeast a0 P ≤ b := by
  classical
  have e : pickLeast a0 P =
      (wellFounded_lt : WellFounded ((· < ·) : A → A → Prop)).min {a | P a} h := by
    unfold pickLeast; simp [h]
  rw [e]
  refine ⟨WellFounded.min_mem _ _ _, fun b hb => ?_⟩
  exact not_lt.1 ((wellFounded_lt : WellFounded ((· < ·) : A → A → Prop)).not_lt_min
    {a | P a} hb)

theorem pickLeast_of_not {A : Type*} [LinearOrder A] [Finite A] (a0 : A) (P : A → Prop)
    (h : ¬ ∃ a, P a) : pickLeast a0 P = a0 := by
  unfold pickLeast; simp [h]

theorem pickLeast_eq_iff {A : Type*} [LinearOrder A] [Finite A] (a0 a : A) (P : A → Prop) :
    pickLeast a0 P = a ↔ (P a ∧ ∀ b < a, ¬ P b) ∨ ((∀ b, ¬ P b) ∧ a = a0) := by
  by_cases h : ∃ b, P b
  · obtain ⟨h1, h2⟩ := pickLeast_spec a0 P h
    constructor
    · rintro rfl
      refine Or.inl ⟨h1, fun b hb hPb => ?_⟩
      exact absurd (h2 b hPb) (not_le.2 hb)
    · rintro (⟨ha, hb⟩ | ⟨hn, -⟩)
      · refine le_antisymm (h2 a ha) (not_lt.1 fun hlt => hb _ hlt h1)
      · exact absurd h (by push Not; exact hn)
  · rw [pickLeast_of_not a0 P h]
    push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨ha, -⟩ | ⟨-, rfl⟩)
      · exact absurd ha (h a)
      · rfl

theorem measurable_pickLeast {X A : Type*} [MeasurableSpace X] [LinearOrder A] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (a0 : A) {T : A → Set X} (hT : ∀ a, MeasurableSet (T a)) :
    Measurable fun x => pickLeast a0 (fun a => x ∈ T a) := by
  classical
  have : Countable A := inferInstance
  refine measurable_to_countable' fun a => ?_
  have : (fun x => pickLeast a0 (fun a => x ∈ T a)) ⁻¹' {a} =
      (T a ∩ ⋂ b : A, ⋂ (_ : b < a), (T b)ᶜ) ∪ ((⋂ b : A, (T b)ᶜ) ∩ {_x | a = a0}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pickLeast_eq_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [this]
  refine ((hT a).inter (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => (hT b).compl)).union
    ((MeasurableSet.iInter fun b => (hT b).compl).inter ?_)
  by_cases h : a = a0
  · simp [h]
  · simp [h]

/-- The set of `x` such that `F x` meets the cylinder `[u]`. -/
def selSet {X A : Type*} (F : X → Set (ℕ → A)) (n : ℕ) (u : Fin n → A) : Set X :=
  {x | (F x ∩ {ξ | ∀ i : Fin n, ξ i = u i}).Nonempty}

theorem measurableSet_selSet {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    {F : X → Set (ℕ → A)} (hF : IsFClosed F) (n : ℕ) (u : Fin n → A) :
    MeasurableSet (selSet F n u) := by
  obtain ⟨E, hE, hFE⟩ := isFClosed_inter_cylinder hF n u
  have : selSet F n u = {x : X | ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty} := by
    ext x
    simp only [selSet, Set.mem_ofPred_eq, ← hFE]
  rw [this]
  exact measurableSet_nonempty_aux hE

/-- The next letter of the selected sequence after the prefix `w`. -/
noncomputable def selNext {X A : Type*} [LinearOrder A] [Finite A] [Nonempty A] (F : X → Set (ℕ → A))
    (x : X) (n : ℕ) (w : Fin n → A) : A :=
  pickLeast (Classical.arbitrary A) (fun a => x ∈ selSet F (n + 1) (Fin.snoc (α := fun _ => A) w a))

/-- The selected prefix words. -/
noncomputable def selPre {X A : Type*} [LinearOrder A] [Finite A] [Nonempty A] (F : X → Set (ℕ → A))
    (x : X) : (n : ℕ) → Fin n → A
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (α := fun _ => A) (selPre F x n) (selNext F x n (selPre F x n))

section
variable {X A : Type*} [LinearOrder A] [Finite A] [Nonempty A] (F : X → Set (ℕ → A))

/-- The selected sequence. -/
noncomputable def selSeq (x : X) (n : ℕ) : A := selNext F x n (selPre F x n)

theorem selPre_eq (x : X) : ∀ (m : ℕ) (i : Fin m), selPre F x m i = selSeq F x i
  | 0, i => i.elim0
  | m + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [selPre, Fin.snoc_last, selSeq]
      rfl
    · simp only [selPre, Fin.snoc_castSucc]
      exact selPre_eq x m j

theorem selPre_eq_fun (x : X) (m : ℕ) : selPre F x m = fun i : Fin m => selSeq F x i :=
  funext (selPre_eq F x m)

end

theorem measurable_selPre {X A : Type*} [MeasurableSpace X] [LinearOrder A] [Finite A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {F : X → Set (ℕ → A)} (hF : IsFClosed F) :
    ∀ n, Measurable fun x => selPre F x n
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_selPre hF n
    have hnext : ∀ w : Fin n → A, Measurable fun x => selNext F x n w := by
      intro w
      exact measurable_pickLeast (Classical.arbitrary A)
        (T := fun a => selSet F (n + 1) (Fin.snoc (α := fun _ => A) w a))
        fun a => measurableSet_selSet hF _ _
    have h2 : Measurable fun x => selNext F x n (selPre F x n) := by
      have : Measurable fun p : X × (Fin n → A) => selNext F p.1 n p.2 :=
        measurable_from_prod_countable_left hnext
      have hp : Measurable fun x => (x, selPre F x n) := measurable_id.prodMk ih
      exact Measurable.comp (g := fun p : X × (Fin n → A) => selNext F p.1 n p.2)
        (f := fun x => (x, selPre F x n)) this hp
    have h3 : Measurable fun p : (Fin n → A) × A => Fin.snoc (α := fun _ => A) p.1 p.2 :=
      measurable_of_finite _
    have hp : Measurable fun x => (selPre F x n, selNext F x n (selPre F x n)) := ih.prodMk h2
    exact Measurable.comp (g := fun p : (Fin n → A) × A => Fin.snoc (α := fun _ => A) p.1 p.2)
      (f := fun x => (selPre F x n, selNext F x n (selPre F x n))) h3 hp

/-- Measurable lexicographically least selection (the first claim of `exists_measurable_lexLeast`). -/
theorem exists_measurable_lexLeast_sel {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    [LinearOrder A] [MeasurableSpace A] [DiscreteMeasurableSpace A] {F : X → Set (ℕ → A)}
    (hF : IsFClosed F) :
    ∃ ξ : X → ℕ → A, (∀ n, Measurable fun x => ξ x n) ∧
      ∀ x, (F x).Nonempty → ξ x ∈ F x ∧ ∀ η ∈ F x, ¬ LexLT η (ξ x) := by
  refine ⟨selSeq F, fun n => ?_, fun x hx => ?_⟩
  · have h1 : Measurable fun x => selPre F x (n + 1) := measurable_selPre hF (n + 1)
    have : (fun x => selSeq F x n) = fun x => selPre F x (n + 1) (Fin.last n) := by
      funext x
      simp only [selPre, Fin.snoc_last, selSeq]
    rw [this]
    exact (measurable_pi_apply (Fin.last n)).comp h1
  · -- invariant
    have inv : ∀ n, x ∈ selSet F n (selPre F x n) := by
      intro n
      induction n with
      | zero => simpa [selSet] using hx
      | succ n ih =>
        obtain ⟨η, hη1, hη2⟩ := ih
        have hex : ∃ a, x ∈ selSet F (n + 1) (Fin.snoc (α := fun _ => A) (selPre F x n) a) := by
          refine ⟨η n, η, hη1, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.snoc_castSucc]; exact hη2 j
        exact (pickLeast_spec _ _ hex).1
    obtain ⟨E, hE, hFE⟩ := hF
    have hmem : selSeq F x ∈ F x := by
      rw [hFE]
      intro k
      obtain ⟨η, hη1, hη2⟩ := inv (k + 1)
      rw [hFE] at hη1
      have hh : (fun i : Fin (k + 1) => η i) = fun i : Fin (k + 1) => selSeq F x i := by
        funext i
        rw [hη2 i, selPre_eq]
      have := hη1 k
      rwa [hh] at this
    refine ⟨hmem, fun η hη hlt => ?_⟩
    obtain ⟨n, hlt1, hlt2⟩ := hlt
    have hex : ∃ a, x ∈ selSet F (n + 1) (Fin.snoc (α := fun _ => A) (selPre F x n) a) := by
      refine ⟨η n, η, hη, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        rw [selPre_eq]
        exact hlt1 j j.2
    have := (pickLeast_spec (Classical.arbitrary A) _ hex).2 (η n) (by
      refine ⟨η, hη, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        rw [selPre_eq]
        exact hlt1 j j.2)
    exact absurd hlt2 (not_lt.2 this)
