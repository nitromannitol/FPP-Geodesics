/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Data.List.Rotate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import Mathlib.Data.List.InsertIdx

/-!
# Cyclic pair sums and insertion into a list

Helpers for `listSum_insertIdx_sub_eq` (Part II, Section 5.1): for a binary
function `c`, the cyclic pair sum `Σ_i c l_i l_{i+1}` over the zip of a list with its rotation, and
the change of this sum when one element is inserted between two cyclically consecutive members.

* `insertionAux_pathSum_insertIdx`: the change of the open path sum under insertion;
* `insertionAux_cyclic_insertIdx_sub`: the same for the cyclic pair sum;
* `insertionAux_listSum_map`: the list sum of a mapped list as a cyclic pair sum.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- Truncation of `zipWith`: a trailing extra element of the first list does not matter. -/
theorem insertionAux_zipWith_append_singleton {α β γ : Type*} (c : α → β → γ) (e : α) :
    ∀ (L : List α) (M : List β), M.length ≤ L.length →
      List.zipWith c (L ++ [e]) M = List.zipWith c L M
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], _ => rfl
  | a :: L, b :: M, h => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact insertionAux_zipWith_append_singleton c e L M (by simpa using h)

/-- The cyclic pair sum of a nonempty list is the open path sum of the closed list. -/
theorem insertionAux_cyclic_eq_path {α : Type*} (c : α → α → ℝ) (x : α) (t : List α) :
    (((x :: t).zip ((x :: t).rotate 1)).map fun p => c p.1 p.2).sum =
      (List.zipWith c (x :: (t ++ [x])) (x :: (t ++ [x])).tail).sum := by
  have hrot : (x :: t).rotate 1 = t ++ [x] := by
    rw [List.rotate_cons_succ, List.rotate_zero]
  have hmap : ((x :: t).zip (t ++ [x])).map (fun p => c p.1 p.2) =
      List.zipWith c (x :: t) (t ++ [x]) := by
    rw [List.zip_eq_zipWith, List.map_zipWith]
  rw [hrot, hmap, List.tail_cons]
  have := insertionAux_zipWith_append_singleton c x (x :: t) (t ++ [x]) (by simp)
  rw [List.cons_append] at this
  rw [this]

/-- The change of the open path sum `Σ_i c P_i P_{i+1}` when `a` is inserted between `P_n` and
`P_{n+1}`. -/
theorem insertionAux_pathSum_insertIdx {α : Type*} (c : α → α → ℝ) (a : α) :
    ∀ (n : ℕ) (P : List α) (u v : α), P[n]? = some u → P[n + 1]? = some v →
      (List.zipWith c (P.insertIdx (n + 1) a) (P.insertIdx (n + 1) a).tail).sum =
        (List.zipWith c P P.tail).sum + c u a + c a v - c u v
  | 0, [], u, v, h, _ => by simp at h
  | 0, [_], u, v, _, h => by simp at h
  | 0, x :: y :: R, u, v, hu, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hu hv
    subst hu hv
    simp only [List.insertIdx_succ_cons, List.insertIdx_zero, List.tail_cons,
      List.zipWith_cons_cons, List.sum_cons]
    ring
  | n + 1, [], u, v, h, _ => by simp at h
  | n + 1, [x], u, v, h, _ => by simp at h
  | n + 1, x :: y :: R, u, v, hu, hv => by
    simp only [List.getElem?_cons_succ] at hu hv
    have ih := insertionAux_pathSum_insertIdx c a n (y :: R) u v hu hv
    simp only [List.insertIdx_succ_cons, List.tail_cons, List.zipWith_cons_cons,
      List.sum_cons] at ih ⊢
    linarith

/-- Inserting at an index that is at most the length commutes with appending a final element. -/
theorem insertionAux_insertIdx_append_singleton {α : Type*} (a x : α) :
    ∀ (l : List α) (i : ℕ), i ≤ l.length → (l ++ [x]).insertIdx i a = l.insertIdx i a ++ [x]
  | _, 0, _ => by simp
  | [], _ + 1, h => by simp at h
  | y :: l, i + 1, h => by
    simp only [List.cons_append, List.insertIdx_succ_cons, List.cons.injEq, true_and]
    exact insertionAux_insertIdx_append_singleton a x l i (by simpa using h)

/-- The change of the cyclic pair sum `Σ_i c l_i l_{i+1}` when `a` is inserted right after position
`j`: the pair `(l_j, l_{j+1})` is replaced by `(l_j, a), (a, l_{j+1})`, indices modulo the length. -/
theorem insertionAux_cyclic_insertIdx_sub {α : Type*} (c : α → α → ℝ) (l : List α) (a : α)
    (j : ℕ) (hj : j < l.length) :
    (((l.insertIdx (j + 1) a).zip ((l.insertIdx (j + 1) a).rotate 1)).map fun p => c p.1 p.2).sum -
        ((l.zip (l.rotate 1)).map fun p => c p.1 p.2).sum =
      c (l[j]'hj) a + c a (l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) -
        c (l[j]'hj) (l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  cases l with
  | nil => simp at hj
  | cons x t =>
    have hjt : j ≤ t.length := by simpa [Nat.lt_succ_iff] using hj
    have hnew : (x :: t).insertIdx (j + 1) a = x :: t.insertIdx j a := rfl
    have e1 := insertionAux_cyclic_eq_path c x (t.insertIdx j a)
    have e2 := insertionAux_cyclic_eq_path c x t
    have happ : t.insertIdx j a ++ [x] = (t ++ [x]).insertIdx j a :=
      (insertionAux_insertIdx_append_singleton a x t j hjt).symm
    have hcons : x :: (t ++ [x]).insertIdx j a = (x :: (t ++ [x])).insertIdx (j + 1) a := rfl
    rw [hnew, e1, e2, happ, hcons]
    -- open path sum of the closed list `x :: t ++ [x]`
    have hP1 : (x :: (t ++ [x]))[j]? = some ((x :: t)[j]'hj) := by
      rw [← List.cons_append, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hP2 : (x :: (t ++ [x]))[j + 1]? = some ((x :: t)[(j + 1) % (x :: t).length]'
        (Nat.mod_lt _ (by simp))) := by
      rw [← List.cons_append]
      by_cases hlt : j + 1 < (x :: t).length
      · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        simp only [Nat.mod_eq_of_lt hlt]
      · have hjeq : j = t.length := by simp at hlt hj; omega
        subst hjeq
        simp
    have key := insertionAux_pathSum_insertIdx c a j (x :: (t ++ [x])) _ _ hP1 hP2
    rw [key]
    ring

/-- The list sum of a mapped list is the cyclic pair sum of the list of indices, for the pair function
`(i, i') ↦ ∮_W f_i df_{i'}`. -/
theorem insertionAux_listSum_map {ι : Type*} (ω : Config) (f : ι → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (l : List ι) :
    listSum ω (l.map f) W =
      ((l.zip (l.rotate 1)).map fun p => loopIntegral ω (f p.1) (f p.2) W).sum := by
  unfold listSum
  rw [← List.map_rotate, List.zip_map, List.map_map]
  rfl

end AhlbergHoffman.A2.Faces
