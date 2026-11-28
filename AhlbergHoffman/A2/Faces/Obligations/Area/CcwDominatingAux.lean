/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import Mathlib.Data.List.Rotate

/-!
# Counterclockwise lists of ends: rotations, sub-lists and uniqueness of the cyclic order

Combinatorial helpers for `exists_isCCWEndList_dominating` (Part II, Sections 5.1 and 5.2). A list of indices `l` with a ray `f a` for each index `a` is counterclockwise when the
rays pairwise do not coalesce and every increasing triple is counterclockwise
(`ccwDom_isCCWEndList_map_iff`). Here we prove that rotations and sub-lists of counterclockwise lists
are counterclockwise, and that two counterclockwise lists with the same ends (up to coalescence) are
rotations of each other up to coalescence (`ccwDom_exists_rotate_forall₂`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-! ### Coalescence is an equivalence relation, and the order of ends respects it -/

theorem ccwDom_coalesce_refl (g : ℕ → ℤ × ℤ) : Coalesce g g :=
  ⟨0, 0, fun _ => rfl⟩

theorem ccwDom_coalesce_symm {g h : ℕ → ℤ × ℤ} (hgh : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hgh
  exact ⟨j, i, fun k => (hij k).symm⟩

theorem ccwDom_coalesce_trans {g h k : ℕ → ℤ × ℤ} (hgh : Coalesce g h) (hhk : Coalesce h k) :
    Coalesce g k := by
  obtain ⟨i, j, hij⟩ := hgh
  obtain ⟨j', l, hjl⟩ := hhk
  refine ⟨i + j', l + j, fun n => ?_⟩
  have h1 := hij (j' + n)
  have h2 := hjl (j + n)
  rw [← Nat.add_assoc] at h1 h2
  rw [h1, ← Nat.add_assoc, Nat.add_comm j j', h2, Nat.add_assoc]

/-- The order of ends is unchanged by replacing each of the three rays by a coalescing ray. -/
theorem ccwDom_endsCCW_congr {a a' b b' c c' : ℕ → ℤ × ℤ} (ha : Coalesce a a')
    (hb : Coalesce b b') (hc : Coalesce c c') : EndsCCW a b c ↔ EndsCCW a' b' c' := by
  have rot : ∀ x y z : ℕ → ℤ × ℤ, EndsCCW x y z ↔ EndsCCW y z x :=
    fun x y z => ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  have e1 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := b) (k := c) ha
  have e2 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := c) (k := a') hb
  have e3 := AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := a') (k := b') hc
  rw [e1, rot a' b c, e2, rot b' c a', e3, rot c' a' b']

/-! ### Recursive description of counterclockwise lists -/

/-- Every member of the list is the base of a counterclockwise triple with each later pair of
members: the triple condition of a counterclockwise list, written recursively. -/
def EndsTri {α : Type*} (f : α → ℕ → ℤ × ℤ) : List α → Prop
  | [] => True
  | a :: t => t.Pairwise (fun b c => EndsCCW (f a) (f b) (f c)) ∧ EndsTri f t

theorem ccwDom_endsTri_iff {α : Type*} (f : α → ℕ → ℤ × ℤ) (l : List α) :
    EndsTri f l ↔ ∀ i j k : ℕ, ∀ (hij : i < j) (hjk : j < k) (hk : k < l.length),
      EndsCCW (f (l[i]'(hij.trans (hjk.trans hk)))) (f (l[j]'(hjk.trans hk))) (f l[k]) := by
  induction l with
  | nil => simp [EndsTri]
  | cons a t ih =>
    rw [EndsTri, ih, List.pairwise_iff_getElem]
    constructor
    · rintro ⟨h1, h2⟩ i j k hij hjk hk
      simp only [List.length_cons] at hk
      cases i with
      | zero =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simpa using h1 j k (by omega) (by omega) (by omega)
      | succ i =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simpa using h2 i j k (by omega) (by omega) (by omega)
    · intro h
      refine ⟨fun i j hi hj hij => ?_, fun i j k hij hjk hk => ?_⟩
      · exact h 0 (i + 1) (j + 1) (by omega) (by omega) (by simp; omega)
      · exact h (i + 1) (j + 1) (k + 1) (by omega) (by omega) (by simp; omega)

theorem ccwDom_isCCWEndList_map_iff {α : Type*} (f : α → ℕ → ℤ × ℤ) (l : List α) :
    IsCCWEndList (l.map f) ↔
      l.Pairwise (fun a b => ¬ Coalesce (f a) (f b)) ∧ EndsTri f l := by
  unfold IsCCWEndList
  rw [List.pairwise_map, ccwDom_endsTri_iff]
  simp only [List.getElem_map, List.length_map]

/-! ### Rotations and sub-lists -/

theorem ccwDom_endsTri_rotate_one {α : Type*} (f : α → ℕ → ℤ × ℤ) :
    ∀ (t : List α) (a : α), EndsTri f (a :: t) → EndsTri f (t ++ [a])
  | [], a, _ => by simp [EndsTri]
  | b :: t, a, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h1' := List.pairwise_cons.1 h1
    have ih := ccwDom_endsTri_rotate_one f t a ⟨h1'.2, h3⟩
    show EndsTri f (b :: (t ++ [a]))
    refine ⟨?_, ih⟩
    rw [List.pairwise_append]
    refine ⟨h2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact (h1'.1 x hx).rotate

theorem ccwDom_endsTri_rotate {α : Type*} (f : α → ℕ → ℤ × ℤ) (l : List α) (k : ℕ)
    (h : EndsTri f l) : EndsTri f (l.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate l k 1]
    generalize l.rotate k = m at ih ⊢
    cases m with
    | nil => simp [EndsTri]
    | cons a t => simpa using ccwDom_endsTri_rotate_one f t a ih

theorem ccwDom_endsTri_sublist {α : Type*} (f : α → ℕ → ℤ × ℤ) {l₀ l : List α}
    (hs : l₀.Sublist l) (h : EndsTri f l) : EndsTri f l₀ := by
  induction hs with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a hs' ih => exact ⟨h.1.sublist hs', ih h.2⟩

/-- A rotation of a counterclockwise list of ends is counterclockwise. -/
theorem ccwDom_isCCWEndList_rotate {α : Type*} (f : α → ℕ → ℤ × ℤ) {l : List α}
    (h : IsCCWEndList (l.map f)) (k : ℕ) : IsCCWEndList ((l.rotate k).map f) := by
  rw [ccwDom_isCCWEndList_map_iff] at h ⊢
  refine ⟨?_, ccwDom_endsTri_rotate f l k h.2⟩
  exact ((List.rotate_perm l k).pairwise_iff
    (fun {a b} hab hba => hab (ccwDom_coalesce_symm hba))).2 h.1

/-- A sub-list of a counterclockwise list of ends is counterclockwise. -/
theorem ccwDom_isCCWEndList_sublist {α : Type*} (f : α → ℕ → ℤ × ℤ) {l₀ l : List α}
    (hs : l₀.Sublist l) (h : IsCCWEndList (l.map f)) : IsCCWEndList (l₀.map f) := by
  rw [ccwDom_isCCWEndList_map_iff] at h ⊢
  exact ⟨h.1.sublist hs, ccwDom_endsTri_sublist f hs h.2⟩

/-! ### Uniqueness of the cyclic order -/

/-- Two lists that are sorted for the order `b < c ↔ EndsCCW a b c` seen from a fixed base `a`, and
that have the same ends, agree entrywise up to coalescence. -/
theorem ccwDom_forall₂_of_pairwise {α : Type*} (f : α → ℕ → ℤ × ℤ) (a : α) (p q : List α)
    (hp : p.Pairwise (fun b c => EndsCCW (f a) (f b) (f c)))
    (hq : q.Pairwise (fun b c => EndsCCW (f a) (f b) (f c)))
    (hnp : p.Pairwise (fun b c => ¬ Coalesce (f b) (f c)))
    (hnq : q.Pairwise (fun b c => ¬ Coalesce (f b) (f c)))
    (hpq : ∀ x ∈ p, ∃ y ∈ q, Coalesce (f x) (f y))
    (hqp : ∀ y ∈ q, ∃ x ∈ p, Coalesce (f y) (f x)) :
    List.Forall₂ (fun x y => Coalesce (f x) (f y)) p q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact List.Forall₂.nil
    | cons y q =>
      obtain ⟨x, hx, -⟩ := hqp y List.mem_cons_self
      simp at hx
  | cons x p ih =>
    cases q with
    | nil =>
      obtain ⟨y, hy, -⟩ := hpq x List.mem_cons_self
      simp at hy
    | cons y q =>
      rw [List.pairwise_cons] at hp hq hnp hnq
      have hxy : Coalesce (f x) (f y) := by
        by_contra hne
        obtain ⟨y₁, hy₁, hxy₁⟩ := hpq x List.mem_cons_self
        obtain ⟨x₁, hx₁, hyx₁⟩ := hqp y List.mem_cons_self
        rcases List.mem_cons.1 hy₁ with h | h
        · exact hne (by rw [← h]; exact hxy₁)
        rcases List.mem_cons.1 hx₁ with h' | h'
        · exact hne (ccwDom_coalesce_symm (by rw [← h']; exact hyx₁))
        have c1 : EndsCCW (f a) (f y) (f x) :=
          (ccwDom_endsCCW_congr (ccwDom_coalesce_refl _) (ccwDom_coalesce_refl _)
            (ccwDom_coalesce_symm hxy₁)).1 (hq.1 y₁ h)
        have c2 : EndsCCW (f a) (f x) (f y) :=
          (ccwDom_endsCCW_congr (ccwDom_coalesce_refl _) (ccwDom_coalesce_refl _)
            (ccwDom_coalesce_symm hyx₁)).1 (hp.1 x₁ h')
        exact c1.not_swap c2
      refine List.Forall₂.cons hxy (ih q hp.2 hq.2 hnp.2 hnq.2 ?_ ?_)
      · intro x' hx'
        obtain ⟨y₂, hy₂, h₂⟩ := hpq x' (List.mem_cons_of_mem _ hx')
        rcases List.mem_cons.1 hy₂ with h | h
        · exfalso
          subst h
          exact hnp.1 x' hx' (ccwDom_coalesce_trans hxy (ccwDom_coalesce_symm h₂))
        · exact ⟨y₂, h, h₂⟩
      · intro y' hy'
        obtain ⟨x₂, hx₂, h₂⟩ := hqp y' (List.mem_cons_of_mem _ hy')
        rcases List.mem_cons.1 hx₂ with h | h
        · exfalso
          subst h
          exact hnq.1 y' hy'
            (ccwDom_coalesce_trans (ccwDom_coalesce_symm hxy) (ccwDom_coalesce_symm h₂))
        · exact ⟨x₂, h, h₂⟩

/-- **Uniqueness of the cyclic order.** Two counterclockwise lists of ends with the same ends (up to
coalescence) are rotations of one another, entrywise up to coalescence. -/
theorem ccwDom_exists_rotate_forall₂ {α : Type*} (f : α → ℕ → ℤ × ℤ) {p q : List α}
    (hp : IsCCWEndList (p.map f)) (hq : IsCCWEndList (q.map f))
    (hpq : ∀ x ∈ p, ∃ y ∈ q, Coalesce (f x) (f y))
    (hqp : ∀ y ∈ q, ∃ x ∈ p, Coalesce (f y) (f x)) :
    ∃ k : ℕ, List.Forall₂ (fun x y => Coalesce (f x) (f y)) p (q.rotate k) := by
  cases p with
  | nil =>
    have hq0 : q = [] := by
      cases q with
      | nil => rfl
      | cons y q =>
        obtain ⟨x, hx, -⟩ := hqp y List.mem_cons_self
        simp at hx
    exact ⟨0, by simp [hq0]⟩
  | cons a p =>
    obtain ⟨y, hy, hay⟩ := hpq a List.mem_cons_self
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
    refine ⟨u.length, ?_⟩
    have hq' := ccwDom_isCCWEndList_rotate f hq u.length
    rw [List.rotate_append_length_eq] at hq' ⊢
    rw [ccwDom_isCCWEndList_map_iff] at hp hq'
    obtain ⟨hpn, hpa, -⟩ := hp
    obtain ⟨hqn, hqy, -⟩ := hq'
    have hpn' := List.pairwise_cons.1 hpn
    have hqn' := List.pairwise_cons.1 hqn
    have hpy : p.Pairwise (fun b c => EndsCCW (f y) (f b) (f c)) :=
      hpa.imp fun {b c} h => (ccwDom_endsCCW_congr hay (ccwDom_coalesce_refl _)
        (ccwDom_coalesce_refl _)).1 h
    refine List.Forall₂.cons hay
      (ccwDom_forall₂_of_pairwise f y p (v ++ u) hpy hqy hpn'.2 hqn'.2 ?_ ?_)
    · intro x' hx'
      obtain ⟨y₂, hy₂, h₂⟩ := hpq x' (List.mem_cons_of_mem _ hx')
      rcases List.mem_append.1 hy₂ with h | h
      · exact ⟨y₂, List.mem_append.2 (Or.inr h), h₂⟩
      · rcases List.mem_cons.1 h with h | h
        · exfalso
          subst h
          exact hpn'.1 x' hx' (ccwDom_coalesce_trans hay (ccwDom_coalesce_symm h₂))
        · exact ⟨y₂, List.mem_append.2 (Or.inl h), h₂⟩
    · intro y' hy'
      have hy'q : y' ∈ u ++ y :: v := by
        rcases List.mem_append.1 hy' with h | h
        · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
        · exact List.mem_append.2 (Or.inl h)
      obtain ⟨x₂, hx₂, h₂⟩ := hqp y' hy'q
      rcases List.mem_cons.1 hx₂ with h | h
      · exfalso
        subst h
        exact hqn'.1 y' hy'
          (ccwDom_coalesce_symm (ccwDom_coalesce_trans h₂ hay))
      · exact ⟨x₂, h, h₂⟩

end AhlbergHoffman.A2.Faces
