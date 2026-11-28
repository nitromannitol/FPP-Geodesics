/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Nat.Count
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Faces.Core.Collection

/-!
# Helper lemmas for `exists_markExtension_of_endCollection`: first representatives, ranks and the mark selection

Part III, Section 4.1: the distinct ends of a measurably enumerated collection are
labelled by the first representatives of their coalescence classes. For `H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ`,
`markExtFirst H ω i` says that `i` is the first index of its class at the origin, `markExtRank H ω i` counts
the first indices below `i`, the mark `j` is *real* when it is the rank of a first index, `markExtN H ω` is the
number of real marks and `markExtSel H ω j` is the index of the first representative of rank `j`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

variable (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)

theorem markExt_coalesce_refl (g : ℕ → ℤ × ℤ) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩

theorem markExt_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

theorem markExt_coalesce_trans {f g h : ℕ → ℤ × ℤ} (h₁ : Coalesce f g) (h₂ : Coalesce g h) :
    Coalesce f h := by
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨j', l, hjl⟩ := h₂
  refine ⟨i + j', j + l, fun k => ?_⟩
  have a := hij (j' + k)
  have b := hjl (j + k)
  have e1 : i + j' + k = i + (j' + k) := by omega
  have e2 : j + (j' + k) = j' + (j + k) := by omega
  have e3 : l + (j + k) = j + l + k := by omega
  rw [e1, a, e2, b, e3]

/-- `i` is the first index of its coalescence class at the origin. -/
def markExtFirst (ω : Config) (i : ℕ) : Prop :=
  ∀ j < i, ¬ Coalesce (H j ω 0) (H i ω 0)

open Classical in
/-- The number of first indices below `i`. -/
noncomputable def markExtRank (ω : Config) (i : ℕ) : ℕ := Nat.count (markExtFirst H ω) i

/-- A mark is *real* when it is the rank of a first index. -/
def markExtReal (ω : Config) (j : ℕ) : Prop :=
  ∃ i, markExtFirst H ω i ∧ markExtRank H ω i = j

open Classical in
/-- The number of real marks (the least unrealised mark). -/
noncomputable def markExtN (ω : Config) : ℕ :=
  if h : ∃ n, ¬ markExtReal H ω n then Nat.find h else 0

open Classical in
/-- The index of the first representative of rank `j`. -/
noncomputable def markExtSel (ω : Config) (j : ℕ) : ℕ :=
  if h : markExtReal H ω j then Classical.choose h else 0

variable {H}

theorem markExtFirst_zero (ω : Config) : markExtFirst H ω 0 :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem markExtRank_zero (ω : Config) : markExtRank H ω 0 = 0 := by
  classical
  simp [markExtRank]

theorem markExtRank_succ_of_first {ω : Config} {i : ℕ} (h : markExtFirst H ω i) :
    markExtRank H ω (i + 1) = markExtRank H ω i + 1 := by
  classical
  unfold markExtRank
  rw [Nat.count_succ, ite_eq_left h]

theorem markExtRank_succ_of_not_first {ω : Config} {i : ℕ} (h : ¬ markExtFirst H ω i) :
    markExtRank H ω (i + 1) = markExtRank H ω i := by
  classical
  unfold markExtRank
  rw [Nat.count_succ, ite_eq_right h, add_zero]

theorem markExtReal_zero (ω : Config) : markExtReal H ω 0 :=
  ⟨0, markExtFirst_zero ω, markExtRank_zero ω⟩

theorem markExtRank_strictMono {ω : Config} {a b : ℕ} (ha : markExtFirst H ω a) (hab : a < b) :
    markExtRank H ω a < markExtRank H ω b := by
  classical
  exact Nat.count_strict_mono ha hab

theorem markExtRank_injOn {ω : Config} {a b : ℕ} (ha : markExtFirst H ω a)
    (hb : markExtFirst H ω b) (h : markExtRank H ω a = markExtRank H ω b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (markExtRank_strictMono ha hab).ne
  · exact hab
  · exact absurd h (markExtRank_strictMono hb hab).ne'

theorem markExt_not_coalesce_of_first {ω : Config} {a b : ℕ} (ha : markExtFirst H ω a)
    (hb : markExtFirst H ω b) (hab : a ≠ b) : ¬ Coalesce (H a ω 0) (H b ω 0) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact hb a h
  · exact fun hc => ha b h (markExt_coalesce_symm hc)

/-- Every rank below the rank of `i` is realised below `i`. -/
theorem markExt_exists_of_lt_rank (ω : Config) (i : ℕ) :
    ∀ j < markExtRank H ω i, ∃ i' < i, markExtFirst H ω i' ∧ markExtRank H ω i' = j := by
  induction i with
  | zero => intro j hj; rw [markExtRank_zero] at hj; exact absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
      intro j hj
      by_cases hf : markExtFirst H ω i
      · rw [markExtRank_succ_of_first hf] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
        · obtain ⟨i', hi', h1, h2⟩ := ih j hj'
          exact ⟨i', Nat.lt_succ_of_lt hi', h1, h2⟩
        · exact ⟨i, Nat.lt_succ_self i, hf, hj'.symm⟩
      · rw [markExtRank_succ_of_not_first hf] at hj
        obtain ⟨i', hi', h1, h2⟩ := ih j hj
        exact ⟨i', Nat.lt_succ_of_lt hi', h1, h2⟩

/-- Real marks form an initial segment. -/
theorem markExtReal_of_le {ω : Config} {j j' : ℕ} (h : markExtReal H ω j') (hj : j ≤ j') :
    markExtReal H ω j := by
  obtain ⟨i, hi, hr⟩ := h
  rcases hj.lt_or_eq with hlt | rfl
  · obtain ⟨i', -, h1, h2⟩ := markExt_exists_of_lt_rank ω i j (hr ▸ hlt)
    exact ⟨i', h1, h2⟩
  · exact ⟨i, hi, hr⟩

/-- At most `m` distinct ends: a real mark is below `m`. -/
theorem markExtReal_lt_of_card {ω : Config} {m : ℕ}
    (hm : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) →
      s.card ≤ m) {j : ℕ} (hj : markExtReal H ω j) : j < m := by
  classical
  obtain ⟨i, hi, hr⟩ := hj
  set s : Finset ℕ := insert i ((Finset.range i).filter (markExtFirst H ω)) with hs
  have hmem : ∀ a ∈ s, markExtFirst H ω a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hi
    · exact (Finset.mem_filter.1 ha).2
  have hcard : s.card = j + 1 := by
    rw [hs, Finset.card_insert_of_notMem (by simp), ← hr]
    unfold markExtRank
    rw [Nat.count_eq_card_filter_range]
  have := hm s (fun a ha b hb hab => markExt_not_coalesce_of_first (hmem a ha) (hmem b hb) hab)
  omega

theorem markExt_not_real_of_card {ω : Config} {m : ℕ}
    (hm : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) →
      s.card ≤ m) : ¬ markExtReal H ω m :=
  fun h => lt_irrefl _ (markExtReal_lt_of_card hm h)

theorem markExtN_eq_find {ω : Config} (h : ∃ n, ¬ markExtReal H ω n) :
    markExtN H ω = (by classical exact Nat.find h) := by
  classical
  unfold markExtN
  rw [dite_eq_left h]

theorem markExtReal_iff_lt_N {ω : Config} {m : ℕ}
    (hm : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) →
      s.card ≤ m) (j : ℕ) : markExtReal H ω j ↔ j < markExtN H ω := by
  classical
  have h : ∃ n, ¬ markExtReal H ω n := ⟨m, markExt_not_real_of_card hm⟩
  have hN : markExtN H ω = Nat.find h := by unfold markExtN; rw [dite_eq_left h]
  rw [hN]
  constructor
  · intro hj
    by_contra hle
    have := markExtReal_of_le hj (not_lt.1 hle)
    exact Nat.find_spec h this
  · intro hlt
    have := Nat.find_min h hlt
    exact not_not.1 this

theorem markExtN_le {ω : Config} {m : ℕ}
    (hm : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) →
      s.card ≤ m) : markExtN H ω ≤ m := by
  classical
  have h : ∃ n, ¬ markExtReal H ω n := ⟨m, markExt_not_real_of_card hm⟩
  have hN : markExtN H ω = Nat.find h := by unfold markExtN; rw [dite_eq_left h]
  rw [hN]
  exact Nat.find_min' h (markExt_not_real_of_card hm)

theorem markExtN_pos {ω : Config} {m : ℕ}
    (hm : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) →
      s.card ≤ m) : 0 < markExtN H ω :=
  (markExtReal_iff_lt_N hm 0).1 (markExtReal_zero ω)

theorem markExtSel_spec {ω : Config} {j : ℕ} (h : markExtReal H ω j) :
    markExtFirst H ω (markExtSel H ω j) ∧ markExtRank H ω (markExtSel H ω j) = j := by
  classical
  unfold markExtSel
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem markExtSel_eq_of_first {ω : Config} {j i : ℕ} (hi : markExtFirst H ω i)
    (hr : markExtRank H ω i = j) : markExtSel H ω j = i := by
  have hreal : markExtReal H ω j := ⟨i, hi, hr⟩
  obtain ⟨h1, h2⟩ := markExtSel_spec hreal
  exact markExtRank_injOn h1 hi (h2.trans hr.symm)

theorem markExtSel_of_not_real {ω : Config} {j : ℕ} (h : ¬ markExtReal H ω j) :
    markExtSel H ω j = 0 := by
  classical
  unfold markExtSel
  rw [dite_eq_right h]

/-- The first representative of the class of `i`. -/
theorem markExt_exists_first_coalesce (ω : Config) (i : ℕ) :
    ∃ f, markExtFirst H ω f ∧ Coalesce (H f ω 0) (H i ω 0) := by
  classical
  have h : ∃ f, Coalesce (H f ω 0) (H i ω 0) := ⟨i, markExt_coalesce_refl _⟩
  refine ⟨Nat.find h, fun l hl hc => ?_, Nat.find_spec h⟩
  exact Nat.find_min h hl (markExt_coalesce_trans hc (Nat.find_spec h))

/-- If the first representatives of two real marks have the same ray at the origin, the marks agree. -/
theorem markExt_eq_of_ray_eq {ω : Config} {j₁ j₂ : ℕ} (h₁ : markExtReal H ω j₁)
    (h₂ : markExtReal H ω j₂)
    (h : ∀ k, H (markExtSel H ω j₁) ω 0 k = H (markExtSel H ω j₂) ω 0 k) : j₁ = j₂ := by
  obtain ⟨f₁, r₁⟩ := markExtSel_spec h₁
  obtain ⟨f₂, r₂⟩ := markExtSel_spec h₂
  have hsel : markExtSel H ω j₁ = markExtSel H ω j₂ := by
    by_contra hne
    exact markExt_not_coalesce_of_first f₁ f₂ hne ⟨0, 0, fun k => by simpa using h k⟩
  rw [← r₁, ← r₂, hsel]

/-! ### Measurability -/

theorem markExt_measurableSet_coalesce (hH : ∀ i, Measurable (H i)) (a b : ℕ) :
    MeasurableSet {ω | Coalesce (H a ω 0) (H b ω 0)} := by
  have hset : {ω | Coalesce (H a ω 0) (H b ω 0)} =
      ⋃ i : ℕ, ⋃ j : ℕ, ⋂ k : ℕ, {ω | H a ω 0 (i + k) = H b ω 0 (j + k)} := by
    ext ω
    simp [Coalesce]
  rw [hset]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k => ?_
  exact measurableSet_eq_fun
    ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hH a)))
    ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hH b)))

theorem markExt_measurableSet_first (hH : ∀ i, Measurable (H i)) (i : ℕ) :
    MeasurableSet {ω | markExtFirst H ω i} := by
  have hset : {ω | markExtFirst H ω i} =
      ⋂ j : ℕ, ⋂ _ : j < i, {ω | Coalesce (H j ω 0) (H i ω 0)}ᶜ := by
    ext ω
    simp [markExtFirst]
  rw [hset]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (markExt_measurableSet_coalesce hH j i).compl

theorem markExt_measurable_rank (hH : ∀ i, Measurable (H i)) (i : ℕ) :
    Measurable fun ω => markExtRank H ω i := by
  classical
  induction i with
  | zero => simp only [markExtRank_zero]; exact measurable_const
  | succ i ih =>
      have hset := markExt_measurableSet_first hH i
      have : (fun ω => markExtRank H ω (i + 1)) =
          fun ω => if markExtFirst H ω i then markExtRank H ω i + 1 else markExtRank H ω i := by
        funext ω
        by_cases hf : markExtFirst H ω i
        · rw [ite_eq_left hf, markExtRank_succ_of_first hf]
        · rw [ite_eq_right hf, markExtRank_succ_of_not_first hf]
      rw [this]
      exact Measurable.ite hset (ih.add_const 1) ih

theorem markExt_measurableSet_real (hH : ∀ i, Measurable (H i)) (j : ℕ) :
    MeasurableSet {ω | markExtReal H ω j} := by
  have hset : {ω | markExtReal H ω j} =
      ⋃ i : ℕ, {ω | markExtFirst H ω i} ∩ {ω | markExtRank H ω i = j} := by
    ext ω
    simp [markExtReal]
  rw [hset]
  exact MeasurableSet.iUnion fun i =>
    (markExt_measurableSet_first hH i).inter
      (measurableSet_eq_fun (markExt_measurable_rank hH i) measurable_const)

theorem markExt_measurable_N (hH : ∀ i, Measurable (H i)) :
    Measurable fun ω => markExtN H ω := by
  classical
  refine measurable_to_countable' fun n => ?_
  have hset : (fun ω => markExtN H ω) ⁻¹' {n} =
      ({ω | ¬ markExtReal H ω n} ∩ ⋂ k : ℕ, ⋂ _ : k < n, {ω | markExtReal H ω k}) ∪
      ({ω | n = 0} ∩ ⋂ k : ℕ, {ω | markExtReal H ω k}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter]
    by_cases h : ∃ n, ¬ markExtReal H ω n
    · have hN : markExtN H ω = Nat.find h := by unfold markExtN; rw [dite_eq_left h]
      rw [hN, Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, fun k hk => not_not.1 (h2 k hk)⟩
      · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
        · exact ⟨h1, fun k hk => not_not.2 (h2 k hk)⟩
        · obtain ⟨k, hk⟩ := h
          exact absurd (h2 k) hk
    · have hN : markExtN H ω = 0 := by unfold markExtN; rw [dite_eq_right h]
      push Not at h
      rw [hN]
      constructor
      · intro hn
        exact Or.inr ⟨hn.symm, h⟩
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact absurd (h n) h1
        · exact h1.symm
  rw [hset]
  refine ((markExt_measurableSet_real hH n).compl.inter ?_).union ?_
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => markExt_measurableSet_real hH k
  · exact (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun k => markExt_measurableSet_real hH k)

theorem markExt_measurable_sel (hH : ∀ i, Measurable (H i)) (j : ℕ) :
    Measurable fun ω => markExtSel H ω j := by
  classical
  refine measurable_to_countable' fun i => ?_
  have hset : (fun ω => markExtSel H ω j) ⁻¹' {i} =
      ({ω | markExtFirst H ω i} ∩ {ω | markExtRank H ω i = j}) ∪
      ({ω | ¬ markExtReal H ω j} ∩ {ω | i = 0}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases h : markExtReal H ω j
    · obtain ⟨h1, h2⟩ := markExtSel_spec h
      constructor
      · intro hs
        exact Or.inl (hs ▸ ⟨h1, h2⟩)
      · rintro (⟨h3, h4⟩ | ⟨h3, -⟩)
        · exact markExtSel_eq_of_first h3 h4
        · exact absurd h h3
    · rw [markExtSel_of_not_real h]
      constructor
      · intro hs
        exact Or.inr ⟨h, hs.symm⟩
      · rintro (⟨h3, h4⟩ | ⟨-, h4⟩)
        · exact absurd ⟨i, h3, h4⟩ h
        · exact h4.symm
  rw [hset]
  exact ((markExt_measurableSet_first hH i).inter
      (measurableSet_eq_fun (markExt_measurable_rank hH i) measurable_const)).union
    ((markExt_measurableSet_real hH j).compl.inter (MeasurableSet.const _))

end AhlbergHoffman.A2.Prescribed
