/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fork counting helpers: leaves of a finite rooted tree of rays

A finite family of rays `a i : ℕ → α` from a common root `o`, tree-like in the sense that `a i k = a j m`
forces `k = m` and agreement before. Truncated at `K i`, their vertices form a finite rooted tree.
`leaf_count`: if `S` consists of vertices with two distinct children, the tree has at least `|S| + 1` leaves
(`L - 1 = ∑ (d⁺ - 1) ≥ q`).
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

variable {α ι : Type*} [DecidableEq α] [Fintype ι] (a : ι → ℕ → α) (K : ι → ℕ) (o : α)

/-- The vertices of the truncated rays. -/
def verts : Finset α :=
  open Classical in Finset.univ.biUnion fun i => (Finset.range (K i + 1)).image (a i)

/-- `u` is a child of `v`: consecutive vertices of a truncated ray. -/
def Child (u v : α) : Prop := ∃ i k, k < K i ∧ a i k = v ∧ a i (k + 1) = u

/-- Tree-like family of rays from the root `o`. -/
structure TreeData : Prop where
  root : ∀ i, a i 0 = o
  tree : ∀ i j k m, a i k = a j m → k = m ∧ ∀ t ≤ k, a i t = a j t

variable {a K o}

theorem mem_verts {v : α} : v ∈ verts a K ↔ ∃ i k, k ≤ K i ∧ a i k = v := by
  classical
  simp only [verts, mem_biUnion, mem_univ, mem_image, mem_range, true_and]
  constructor
  · rintro ⟨i, k, hk, h⟩; exact ⟨i, k, by omega, h⟩
  · rintro ⟨i, k, hk, h⟩; exact ⟨i, k, by omega, h⟩

omit [DecidableEq α] [Fintype ι] in
theorem TreeData.child_unique (h : TreeData a o) {u v v' : α} (h1 : Child a K u v)
    (h2 : Child a K u v') : v = v' := by
  obtain ⟨i, k, -, rfl, e1⟩ := h1
  obtain ⟨j, m, -, rfl, e2⟩ := h2
  obtain ⟨hkm, hag⟩ := h.tree i j (k + 1) (m + 1) (e1.trans e2.symm)
  have : k = m := by omega
  subst this
  exact hag k (by omega)

theorem TreeData.child_mem (h : TreeData a o) {u v : α} (hc : Child a K u v) :
    u ∈ verts a K ∧ u ≠ o ∧ v ∈ verts a K := by
  obtain ⟨i, k, hk, rfl, rfl⟩ := hc
  refine ⟨mem_verts.2 ⟨i, k + 1, hk, rfl⟩, fun h0 => ?_, mem_verts.2 ⟨i, k, hk.le, rfl⟩⟩
  have := (h.tree i i (k + 1) 0 (h0.trans (h.root i).symm)).1
  omega

theorem TreeData.exists_child (h : TreeData a o) {u : α} (hu : u ∈ verts a K) (hne : u ≠ o) :
    ∃ v, Child a K u v := by
  obtain ⟨i, k, hk, rfl⟩ := mem_verts.1 hu
  cases k with
  | zero => exact absurd (h.root i) hne
  | succ k => exact ⟨a i k, i, k, by omega, rfl, rfl⟩

/-- The leaves: vertices with no child. -/
noncomputable def leaves (a : ι → ℕ → α) (K : ι → ℕ) : Finset α :=
  open Classical in (verts a K).filter fun v => ¬ ∃ u, Child a K u v

theorem mem_leaves {v : α} : v ∈ leaves a K ↔ v ∈ verts a K ∧ ¬ ∃ u, Child a K u v := by
  classical
  simp [leaves]

/-- A leaf is the last vertex of a truncated ray. -/
theorem exists_of_mem_leaves {v : α} (hv : v ∈ leaves a K) : ∃ i, a i (K i) = v := by
  obtain ⟨hv, hl⟩ := mem_leaves.1 hv
  obtain ⟨i, k, hk, rfl⟩ := mem_verts.1 hv
  by_cases h : k = K i
  · subst h; exact ⟨i, rfl⟩
  · exact absurd ⟨a i (k + 1), i, k, by omega, rfl, rfl⟩ hl

/-- Two leaves met by the forward tails of their rays coincide. -/
theorem TreeData.leaf_eq (h : TreeData a o) {i j : ι} {t t' : ℕ}
    (hi : a i (K i) ∈ leaves a K) (hj : a j (K j) ∈ leaves a K) (hti : K i ≤ t) (htj : K j ≤ t')
    (he : a i t = a j t') : a i (K i) = a j (K j) := by
  obtain ⟨htt, hag⟩ := h.tree i j t t' he
  subst htt
  have hl := (mem_leaves.1 hi).2
  have hl' := (mem_leaves.1 hj).2
  rcases lt_trichotomy (K i) (K j) with hlt | heq | hgt
  · exact absurd ⟨a j (K i + 1), j, K i, hlt, (hag (K i) hti).symm, rfl⟩ hl
  · rw [← heq] at *; exact hag (K i) hti
  · exact absurd ⟨a i (K j + 1), i, K j, hgt, hag (K j) (by omega), rfl⟩ hl'

open Classical in
/-- **Leaf count**: if `S` consists of vertices with two distinct children, there are at least `|S| + 1`
leaves. -/
theorem TreeData.leaf_count (h : TreeData a o) [Nonempty ι] (S : Finset α)
    (hS : ∀ s ∈ S, s ∈ verts a K ∧ ∃ u u', u ≠ u' ∧ Child a K u s ∧ Child a K u' s) :
    S.card + 1 ≤ (leaves a K).card := by
  set V := verts a K with hV
  have hoV : o ∈ V := mem_verts.2 ⟨Classical.arbitrary ι, 0, Nat.zero_le _, h.root _⟩
  let par : α → α := fun u => if hu : ∃ v, Child a K u v then hu.choose else u
  have hpar : ∀ u v, Child a K u v → par u = v := fun u v hc => by
    have hex : ∃ v, Child a K u v := ⟨v, hc⟩
    simp only [par, dite_eq_left hex]
    exact h.child_unique hex.choose_spec hc
  set V' := V.erase o with hV'
  have hmap : ∀ u ∈ V', par u ∈ V := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_erase.1 hu
    obtain ⟨v, hv⟩ := h.exists_child hu2 hu1
    rw [hpar u v hv]; exact (h.child_mem hv).2.2
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hfib : ∀ v ∈ V, (if v ∈ leaves a K then 0 else 1) + (if v ∈ S then 1 else 0) ≤
      (V'.filter fun u => par u = v).card := by
    intro v hv
    have hch : ∀ u, Child a K u v → u ∈ V'.filter fun u => par u = v := by
      intro u hu
      obtain ⟨h1, h2, -⟩ := h.child_mem hu
      exact mem_filter.2 ⟨mem_erase.2 ⟨h2, h1⟩, hpar u v hu⟩
    by_cases hl : v ∈ leaves a K
    · have hS' : v ∉ S := by
        intro hvS
        obtain ⟨-, u, u', -, hu, -⟩ := hS v hvS
        exact (mem_leaves.1 hl).2 ⟨u, hu⟩
      rw [ite_eq_left hl, ite_eq_right hS']; omega
    · have hne : ∃ u, Child a K u v := by
        by_contra hno
        exact hl (mem_leaves.2 ⟨hv, hno⟩)
      by_cases hvS : v ∈ S
      · obtain ⟨-, u, u', hne', hu, hu'⟩ := hS v hvS
        have : ({u, u'} : Finset α) ⊆ V'.filter fun u => par u = v := by
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact hch _ hu
          · rw [mem_singleton.1 hx]; exact hch _ hu'
        have := card_le_card this
        rw [card_pair hne'] at this
        rw [ite_eq_right hl, ite_eq_left hvS]; omega
      · obtain ⟨u, hu⟩ := hne
        have : 0 < (V'.filter fun u => par u = v).card := card_pos.2 ⟨u, hch u hu⟩
        rw [ite_eq_right hl, ite_eq_right hvS]; omega
  have hsum := sum_le_sum (fun v hv => hfib v hv)
  rw [← hcard, sum_add_distrib] at hsum
  have hL : ∀ v ∈ V, (if v ∈ leaves a K then 0 else 1) = (if v ∈ leaves a K then 0 else 1) := fun _ _ => rfl
  have hsub : leaves a K ⊆ V := fun v hv => (mem_leaves.1 hv).1
  have e1 : ∑ v ∈ V, (if v ∈ leaves a K then 0 else 1) = V.card - (leaves a K).card := by
    have hc := card_filter (fun v => v ∉ leaves a K) V
    simp only [ite_not] at hc
    rw [← hc]
    have : V.filter (fun v => v ∉ leaves a K) = V \ leaves a K := by
      ext x; simp [and_comm]
    rw [this, card_sdiff_of_subset hsub]
  have hSV : S ⊆ V := fun s hs => (hS s hs).1
  have e2 : ∑ v ∈ V, (if v ∈ S then 1 else 0) = S.card := by
    rw [← card_filter (fun v => v ∈ S)]; simp [Finset.filter_mem_eq_inter, inter_eq_right.2 hSV]
  rw [e1, e2, card_erase_of_mem hoV] at hsum
  have h1 : (leaves a K).card ≤ V.card := card_le_card hsub
  have h2 : 0 < V.card := card_pos.2 ⟨o, hoV⟩
  omega

end AhlbergHoffman.Bigeo.Part2.ForkCount
