/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Discrete

/-!
# Incomparable binary trees in closed sets of sequences

An uncountable closed set of sequences contains the branches of an incomparable binary tree of
prefixes, and conversely such a tree inside a closed set gives continuum many points.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.A2.PartD

section Forward

variable {α : Type*} [Countable α] [TopologicalSpace α] [DiscreteTopology α]

/-- A node: a length and a sequence whose prefix of that length is a prefix of a point of `X`. -/
private def BTGood (X : Set (ℕ → α)) (p : ℕ × (ℕ → α)) : Prop :=
  ∃ x ∈ X, ∀ i < p.1, x i = p.2 i

omit [Countable α] in
private theorem bt_step {X : Set (ℕ → α)} (hX : Perfect X) (p : {p : ℕ × (ℕ → α) // BTGood X p}) :
    ∃ q : {p : ℕ × (ℕ → α) // BTGood X p} × {p : ℕ × (ℕ → α) // BTGood X p},
      (p.1.1 < q.1.1.1 ∧ (∀ i < p.1.1, q.1.1.2 i = p.1.2 i)) ∧
      (p.1.1 < q.2.1.1 ∧ (∀ i < p.1.1, q.2.1.2 i = p.1.2 i)) ∧
      ∃ i < min q.1.1.1 q.2.1.1, q.1.1.2 i ≠ q.2.1.2 i := by
  obtain ⟨⟨n, f⟩, x, hxX, hx⟩ := p
  have hacc := hX.acc x hxX
  rw [accPt_iff_nhds] at hacc
  have hnhds : {z : ℕ → α | ∀ i < n, z i = x i} ∈ 𝓝 x := by
    have : {z : ℕ → α | ∀ i < n, z i = x i} = ⋂ i ∈ Finset.range n, {z | z i = x i} := by
      ext z; simp
    rw [this, Filter.biInter_finset_mem]
    intro i _
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {x i}).mem_nhds rfl)
  obtain ⟨y, ⟨hyU, hyX⟩, hyx⟩ := hacc _ hnhds
  have hex : ∃ j, y j ≠ x j := by
    by_contra h
    push Not at h
    exact hyx (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨(⟨(max n j + 1, x), x, hxX, fun _ _ => rfl⟩,
    ⟨(max n j + 1, y), y, hyX, fun _ _ => rfl⟩), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Nat.lt_succ_of_le (le_max_left _ _)
  · intro i hi; exact hx i hi
  · exact Nat.lt_succ_of_le (le_max_left _ _)
  · intro i hi; exact (hyU i hi).trans (hx i hi)
  · refine ⟨j, ?_, hj.symm⟩
    exact lt_min (Nat.lt_succ_of_le (le_max_right _ _)) (Nat.lt_succ_of_le (le_max_right _ _))

end Forward

private def btNode {N : Type*} (root : N) (ch : N → Bool → N) : List Bool → N
  | [] => root
  | b :: l => ch (btNode root ch l) b

/-- An uncountable closed set of sequences contains the branches of an incomparable binary tree of
prefixes. -/
theorem exists_binary_tree_of_not_countable {α : Type*} [Countable α] [TopologicalSpace α]
    [DiscreteTopology α] {S : Set (ℕ → α)} (hS : IsClosed S) (hc : ¬ S.Countable) :
    ∃ (len : List Bool → ℕ) (T : List Bool → ℕ → α),
      (∀ σ, ∃ g ∈ S, ∀ i < len σ, g i = T σ i) ∧
      (∀ σ (b : Bool), len σ < len (σ ++ [b])) ∧
      (∀ σ (b : Bool), ∀ i < len σ, T (σ ++ [b]) i = T σ i) ∧
      (∀ σ, ∃ i < min (len (σ ++ [false])) (len (σ ++ [true])),
        T (σ ++ [false]) i ≠ T (σ ++ [true]) i) := by
  obtain ⟨X, hX, hne, hXS⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hS hc
  obtain ⟨x0, hx0⟩ := hne
  choose st hst using bt_step hX
  let root : {p : ℕ × (ℕ → α) // BTGood X p} := ⟨(0, x0), x0, hx0, fun _ h => absurd h (by simp)⟩
  let ch : {p : ℕ × (ℕ → α) // BTGood X p} → Bool →
      {p : ℕ × (ℕ → α) // BTGood X p} := fun r b => cond b (st r).2 (st r).1
  let G : List Bool → {p : ℕ × (ℕ → α) // BTGood X p} := fun σ => btNode root ch σ.reverse
  have hG : ∀ σ (b : Bool), G (σ ++ [b]) = ch (G σ) b := by
    intro σ b; simp [G, btNode]
  refine ⟨fun σ => (G σ).1.1, fun σ => (G σ).1.2, ?_, ?_, ?_, ?_⟩
  · intro σ
    obtain ⟨x, hx, hxg⟩ := (G σ).2
    exact ⟨x, hXS hx, hxg⟩
  · intro σ b
    show (G σ).1.1 < (G (σ ++ [b])).1.1
    rw [hG]
    cases b
    · exact (hst (G σ)).1.1
    · exact (hst (G σ)).2.1.1
  · intro σ b i hi
    show (G (σ ++ [b])).1.2 i = (G σ).1.2 i
    rw [hG]
    cases b
    · exact (hst (G σ)).1.2 i hi
    · exact (hst (G σ)).2.1.2 i hi
  · intro σ
    show ∃ i < min (G (σ ++ [false])).1.1 (G (σ ++ [true])).1.1,
      (G (σ ++ [false])).1.2 i ≠ (G (σ ++ [true])).1.2 i
    rw [hG, hG]
    exact (hst (G σ)).2.2


/-- The prefix of a branch `β` of length `n`. -/
private def btPath (β : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => btPath β n ++ [β n]

private theorem btPath_len_le (len : List Bool → ℕ)
    (hlen : ∀ σ (b : Bool), len σ < len (σ ++ [b])) (β : ℕ → Bool) (n : ℕ) :
    n ≤ len (btPath β n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlen _ _))

private theorem btPath_agree {α : Type*} (len : List Bool → ℕ) (T : List Bool → ℕ → α)
    (hlen : ∀ σ (b : Bool), len σ < len (σ ++ [b]))
    (hext : ∀ σ (b : Bool), ∀ i < len σ, T (σ ++ [b]) i = T σ i) (β : ℕ → Bool)
    {m n : ℕ} (hmn : m ≤ n) : ∀ i < len (btPath β m), T (btPath β n) i = T (btPath β m) i := by
  induction n, hmn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hmn ih =>
    intro i hi
    have hi' : i < len (btPath β n) := by
      have : len (btPath β m) ≤ len (btPath β n) := by
        clear ih hi
        induction n, hmn using Nat.le_induction with
        | base => exact le_rfl
        | succ n _ ih' => exact ih'.trans (hlen _ _).le
      exact lt_of_lt_of_le hi this
    show T (btPath β n ++ [β n]) i = _
    rw [hext _ _ _ hi', ih i hi]

private theorem btPath_agree' {α : Type*} (len : List Bool → ℕ) (T : List Bool → ℕ → α)
    (hlen : ∀ σ (b : Bool), len σ < len (σ ++ [b]))
    (hext : ∀ σ (b : Bool), ∀ i < len σ, T (σ ++ [b]) i = T σ i) (β : ℕ → Bool)
    {m n : ℕ} (i : ℕ) (hm : i < len (btPath β m)) (hn : i < len (btPath β n)) :
    T (btPath β m) i = T (btPath β n) i := by
  rcases le_total m n with h | h
  · exact (btPath_agree len T hlen hext β h i hm).symm
  · exact btPath_agree len T hlen hext β h i hn

/-- Conversely, the branches of such a tree inside a closed set give continuum many points. -/
theorem continuum_le_card_of_binary_tree {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {S : Set (ℕ → α)} (hS : IsClosed S) (len : List Bool → ℕ) (T : List Bool → ℕ → α)
    (hne : ∀ σ, ∃ g ∈ S, ∀ i < len σ, g i = T σ i)
    (hlen : ∀ σ (b : Bool), len σ < len (σ ++ [b]))
    (hext : ∀ σ (b : Bool), ∀ i < len σ, T (σ ++ [b]) i = T σ i)
    (hsplit : ∀ σ, ∃ i < min (len (σ ++ [false])) (len (σ ++ [true])),
        T (σ ++ [false]) i ≠ T (σ ++ [true]) i) :
    Cardinal.continuum ≤ Cardinal.mk S := by
  have hlt : ∀ (β : ℕ → Bool) (i : ℕ), i < len (btPath β (i + 1)) := fun β i =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (btPath_len_le len hlen β (i + 1))
  let g : (ℕ → Bool) → ℕ → α := fun β i => T (btPath β (i + 1)) i
  have hg : ∀ β n, ∀ i < len (btPath β n), g β i = T (btPath β n) i := fun β n i hi =>
    btPath_agree' len T hlen hext β i (hlt β i) hi
  have hmem : ∀ β, g β ∈ S := by
    intro β
    choose h hhS hh using fun n => hne (btPath β n)
    refine hS.mem_of_tendsto (f := fun n => h n) (b := atTop) ?_
      (Eventually.of_forall hhS)
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hi : i < len (btPath β n) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hn) (btPath_len_le len hlen β n)
    rw [hh n i hi, hg β n i hi]
  have hinj : Function.Injective (fun β : ℕ → Bool => (⟨g β, hmem β⟩ : S)) := by
    intro β β' hββ
    by_contra hne'
    have hex : ∃ n, β n ≠ β' n := by
      by_contra h
      push Not at h
      exact hne' (funext h)
    classical
    let n := Nat.find hex
    have hn : β n ≠ β' n := Nat.find_spec hex
    have hlt' : ∀ k < n, β k = β' k := fun k hk => by
      have := Nat.find_min hex hk
      push Not at this
      exact this
    have hpath : ∀ k ≤ n, btPath β k = btPath β' k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        show btPath β k ++ [β k] = btPath β' k ++ [β' k]
        rw [ih (Nat.le_of_succ_le hk), hlt' k hk]
    obtain ⟨i, hi, hdiff⟩ := hsplit (btPath β n)
    have hgg : g β i = g β' i := congrFun (congrArg Subtype.val hββ) i
    have hP : btPath β' n = btPath β n := (hpath n le_rfl).symm
    have h1 := lt_min_iff.1 hi
    cases hb : β n <;> cases hb' : β' n
    · exact hn (hb.trans hb'.symm)
    · have p1 : btPath β (n + 1) = btPath β n ++ [false] := by simp [btPath, hb]
      have p2 : btPath β' (n + 1) = btPath β n ++ [true] := by simp [btPath, hP, hb']
      have e1 := hg β (n + 1) i (by rw [p1]; exact h1.1)
      have e2 := hg β' (n + 1) i (by rw [p2]; exact h1.2)
      rw [p1] at e1
      rw [p2] at e2
      rw [e1, e2] at hgg
      exact hdiff hgg
    · have p1 : btPath β (n + 1) = btPath β n ++ [true] := by simp [btPath, hb]
      have p2 : btPath β' (n + 1) = btPath β n ++ [false] := by simp [btPath, hP, hb']
      have e1 := hg β (n + 1) i (by rw [p1]; exact h1.2)
      have e2 := hg β' (n + 1) i (by rw [p2]; exact h1.1)
      rw [p1] at e1
      rw [p2] at e2
      rw [e1, e2] at hgg
      exact hdiff hgg.symm
    · exact hn (hb.trans hb'.symm)
  have := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  simpa using this

end AhlbergHoffman.A2.PartD
