/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalk
public import AhlbergHoffman.A2.Faces.Obligations.Area.Insertion
public import AhlbergHoffman.A2.Faces.Obligations.Area.CcwDominatingAux
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.InsertIdx

/-!
# Monotonicity of list sums: helpers

Helpers for `listSum_nonneg_and_le_of_sublist` (Part II, Section 5.1). Lists of at
most two potentials have list sum zero (`listSumMono_listSum_eq_zero_of_length_le_two`); deleting
one member of a counterclockwise list with at least three members lowers the list sum
(`listSumMono_listSum_eraseIdx_le`, the insertion identity read backwards, with a rotation when the
first member is deleted); hence the list sum is monotone along sub-lists with at least two members
(`listSumMono_le_of_sublist`) and nonnegative (`listSumMono_nonneg`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-! ### Rotation invariance of the list sum -/

theorem listSumMono_zip_rotate_one {α β : Type*} (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) :
    (l₁.rotate 1).zip (l₂.rotate 1) = (l₁.zip l₂).rotate 1 := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b s₂ => simp at h
  | cons a s₁ =>
    cases l₂ with
    | nil => simp at h
    | cons b s₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [List.zip_append h]

theorem listSumMono_listSum_rotate_one (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (W : List (ℤ × ℤ)) :
    listSum ω (fs.rotate 1) W = listSum ω fs W := by
  unfold listSum
  have hz := listSumMono_zip_rotate_one fs (fs.rotate 1) (by simp)
  rw [hz, List.map_rotate]
  exact List.Perm.sum_eq (List.rotate_perm _ 1)

/-! ### Lists of at most two members -/

/-- A Busemann function is dominated by the passage time on every pair of vertices. -/
theorem listSumMono_dom {ω : Config} {ι : Type*} {H : ι → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ι → ℤ × ℤ → ℤ × ℤ → ℝ} (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (i : ι) (x y : ℤ × ℤ) :
    |B i 0 x - B i 0 y| ≤ (passageTime ω x y : ℝ) := by
  have hc := isCocycle_of_isBusemann (hB i) 0 x y
  have hd := isDominated_of_isBusemann (hB i) x y
  rw [abs_sub_comm, show B i 0 y - B i 0 x = B i x y by linarith]
  exact hd

/-- A list of at most two potentials has list sum zero. -/
theorem listSumMono_listSum_eq_zero_of_length_le_two {ω : Config} {ι : Type*}
    {H : ι → ℤ × ℤ → ℕ → ℤ × ℤ} {B : ι → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (l : List ι) (hl : l.length ≤ 2) (z : ℤ × ℤ) :
    listSum ω (l.map fun i => B i 0) (unitFace z) = 0 := by
  have hpair : ∀ p ∈ (unitFace z).zip ((unitFace z).rotate 1), ∀ i : ι,
      |B i 0 p.1 - B i 0 p.2| ≤ (passageTime ω p.1 p.2 : ℝ) :=
    fun p _ i => listSumMono_dom hB i p.1 p.2
  match l, hl with
  | [], _ => simp
  | [a], _ =>
    have h := loopIntegral_add_swap ω (B a 0) (B a 0) (unitFace z) (fun p hp => hpair p hp a)
      (fun p hp => hpair p hp a)
    simp only [List.map_cons, List.map_nil, listSum_singleton]
    linarith
  | [a, b], _ =>
    have h := loopIntegral_add_swap ω (B a 0) (B b 0) (unitFace z) (fun p hp => hpair p hp a)
      (fun p hp => hpair p hp b)
    simpa [listSum, List.rotate] using h
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-! ### Deleting one member from a counterclockwise list -/

/-- A sub-list that is shorter than the list misses a member: it is a sub-list of the list with one
position deleted. -/
theorem listSumMono_exists_eraseIdx {α : Type*} {l₁ l₂ : List α} (hs : l₁.Sublist l₂)
    (hlt : l₁.length < l₂.length) : ∃ p, p < l₂.length ∧ l₁.Sublist (l₂.eraseIdx p) := by
  induction hs with
  | slnil => simp at hlt
  | cons a hs' _ => exact ⟨0, by simp, by simpa using hs'⟩
  | cons_cons a hs' ih =>
    obtain ⟨p, hp, hsub⟩ := ih (by simpa using hlt)
    exact ⟨p + 1, by simpa using hp, by simpa using hsub.cons_cons a⟩

/-- Deleting one member from a counterclockwise list that keeps at least two members lowers the
list sum. -/
theorem listSumMono_listSum_eraseIdx_le (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l : List ι) (hl : IsCCWEndList (l.map fun i => H i 0)) (p : ℕ) (hp : p < l.length)
    (h2 : 2 ≤ (l.eraseIdx p).length) (z : ℤ × ℤ) :
    listSum ω ((l.eraseIdx p).map fun i => B i 0) (unitFace z) ≤
      listSum ω (l.map fun i => B i 0) (unitFace z) := by
  have htccw : IsCCWEndList ((l.eraseIdx p).map fun i => H i 0) :=
    ccwDom_isCCWEndList_sublist (fun i => H i 0) (List.eraseIdx_sublist l p) hl
  have hlen : (l.eraseIdx p).length = l.length - 1 := List.length_eraseIdx_of_lt hp
  cases p with
  | succ j =>
    have hj : j < (l.eraseIdx (j + 1)).length := by omega
    have hrec := List.insertIdx_eraseIdx_getElem hp
    have hins : IsCCWEndList (((l.eraseIdx (j + 1)).insertIdx (j + 1) (l[j + 1]'hp)).map
        fun i => H i 0) := by
      rw [hrec]
      exact hl
    have h := listSum_insertIdx_sub_eq ω hω H B hH hB (l.eraseIdx (j + 1)) htccw h2
      (l[j + 1]'hp) j hj hins z
    rw [hrec] at h
    have h3 : 0 ≤ listSum ω (l.map fun i => B i 0) (unitFace z) -
        listSum ω ((l.eraseIdx (j + 1)).map fun i => B i 0) (unitFace z) := by
      rw [h]
      exact ENNReal.toReal_nonneg
    linarith
  | zero =>
    obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
      cases l with
      | nil => simp at hp
      | cons a t => exact ⟨a, t, rfl⟩
    simp only [List.eraseIdx_cons_zero] at htccw h2 ⊢
    obtain ⟨j, hj⟩ : ∃ j, t.length = j + 1 := ⟨t.length - 1, by omega⟩
    have hrot : IsCCWEndList ((t ++ [a]).map fun i => H i 0) := by
      have := ccwDom_isCCWEndList_rotate (fun i => H i 0) hl 1
      simpa using this
    have heq : t.insertIdx (j + 1) a = t ++ [a] := by
      rw [← hj]
      exact List.insertIdx_length_self
    have hjl : j < t.length := by omega
    have h := listSum_insertIdx_sub_eq ω hω H B hH hB t htccw h2 a j hjl
      (by rw [heq]; exact hrot) z
    rw [heq] at h
    have h3 : 0 ≤ listSum ω ((t ++ [a]).map fun i => B i 0) (unitFace z) -
        listSum ω (t.map fun i => B i 0) (unitFace z) := by
      rw [h]
      exact ENNReal.toReal_nonneg
    have hrotsum : listSum ω ((a :: t).map fun i => B i 0) (unitFace z) =
        listSum ω ((t ++ [a]).map fun i => B i 0) (unitFace z) := by
      rw [← listSumMono_listSum_rotate_one ω ((a :: t).map fun i => B i 0) (unitFace z),
        ← List.map_rotate]
      simp
    rw [hrotsum]
    linarith

/-! ### Monotonicity and nonnegativity -/

/-- The list sum of a sub-list with at least two members of a counterclockwise list is at most that
of the list. -/
theorem listSumMono_le_of_sublist (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (z : ℤ × ℤ) :
    ∀ (n : ℕ) (l₁ l₂ : List ι), l₂.length ≤ n → IsCCWEndList (l₂.map fun i => H i 0) →
      l₁.Sublist l₂ → 2 ≤ l₁.length →
      listSum ω (l₁.map fun i => B i 0) (unitFace z) ≤
        listSum ω (l₂.map fun i => B i 0) (unitFace z) := by
  intro n
  induction n with
  | zero =>
    intro l₁ l₂ hn _ hs h2
    have := hs.length_le
    omega
  | succ n ih =>
    intro l₁ l₂ hn hl hs h2
    rcases hs.length_le.eq_or_lt with heq | hlt
    · rw [hs.eq_of_length heq]
    · obtain ⟨p, hp, hsub⟩ := listSumMono_exists_eraseIdx hs hlt
      have hlen : (l₂.eraseIdx p).length = l₂.length - 1 := List.length_eraseIdx_of_lt hp
      have h1 := ih l₁ (l₂.eraseIdx p) (by omega)
        (ccwDom_isCCWEndList_sublist (fun i => H i 0) (List.eraseIdx_sublist l₂ p) hl) hsub h2
      exact h1.trans (listSumMono_listSum_eraseIdx_le ω hω H B hH hB l₂ hl p hp
        (h2.trans hsub.length_le) z)

/-- The list sum of a counterclockwise list is nonnegative. -/
theorem listSumMono_nonneg (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l : List ι) (hl : IsCCWEndList (l.map fun i => H i 0)) (z : ℤ × ℤ) :
    0 ≤ listSum ω (l.map fun i => B i 0) (unitFace z) := by
  by_cases h : l.length ≤ 2
  · rw [listSumMono_listSum_eq_zero_of_length_le_two hB l h z]
  · have hlen : (l.take 2).length = 2 := by simp; omega
    have hle := listSumMono_le_of_sublist ω hω H B hH hB z l.length (l.take 2) l le_rfl hl
      (List.take_sublist 2 l) hlen.ge
    rwa [listSumMono_listSum_eq_zero_of_length_le_two hB (l.take 2) hlen.le z] at hle

/-- Assembly of `listSum_nonneg_and_le_of_sublist`. -/
theorem listSumMono_main (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l l₀ : List ι) (hl : IsCCWEndList (l.map fun i => H i 0)) (hsub : l₀.Sublist l)
    (z : ℤ × ℤ) :
    0 ≤ listSum ω (l₀.map fun i => B i 0) (unitFace z) ∧
      listSum ω (l₀.map fun i => B i 0) (unitFace z) ≤
        listSum ω (l.map fun i => B i 0) (unitFace z) := by
  have hl₀ : IsCCWEndList (l₀.map fun i => H i 0) :=
    ccwDom_isCCWEndList_sublist (fun i => H i 0) hsub hl
  refine ⟨listSumMono_nonneg ω hω H B hH hB l₀ hl₀ z, ?_⟩
  by_cases h : 2 ≤ l₀.length
  · exact listSumMono_le_of_sublist ω hω H B hH hB z l.length l₀ l le_rfl hl hsub h
  · rw [listSumMono_listSum_eq_zero_of_length_le_two hB l₀ (by omega) z]
    exact listSumMono_nonneg ω hω H B hH hB l hl z

end AhlbergHoffman.A2.Faces
