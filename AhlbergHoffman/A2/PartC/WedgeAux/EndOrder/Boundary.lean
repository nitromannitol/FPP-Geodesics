/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.TreeAngle

/-! # Square-boundary arcs followed by disjoint exterior paths -/

@[expose] public section

open SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem sqPt_ne_zero {r : ℤ} (hr : 0 < r) (s : ℤ) : sqPt r s ≠ 0 := by
  intro h
  have hn := (sqPt_mem hr s).2
  rw [h] at hn
  exact hn ⟨by simpa using hr, by simpa using hr, by simpa using hr, by simpa using hr⟩

theorem inBox_of_inClosedBox {r R : ℤ} (h : r < R) {z : ℤ × ℤ}
    (hz : InClosedBox r z) : InBox R z := by
  unfold InClosedBox at hz
  unfold InBox
  omega

theorem sqPt_injective_interval {r s : ℤ} (hr : 0 < r) {L : ℕ} (hL : (L : ℤ) < 8 * r)
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (he : sqPt r (s + i) = sqPt r (s + j)) : i = j := by
  rcases le_total i j with hij | hji
  · have := sqPt_inj hr (by omega) (by omega) he
    omega
  · have := sqPt_inj hr (by omega) (by omega) he.symm
    omega

/-- Follow a clockwise square-boundary arc, then the path `f`. -/
def boundaryThen (f : ℕ → ℤ × ℤ) (r s : ℤ) (L i : ℕ) : ℤ × ℤ :=
  if i ≤ L then sqPt r (s + i) else f (i - L)

theorem boundaryThen_arc (f : ℕ → ℤ × ℤ) (r s : ℤ) {L i : ℕ} (hi : i ≤ L) :
    boundaryThen f r s L i = sqPt r (s + i) := ite_eq_left hi

theorem boundaryThen_tail {f : ℕ → ℤ × ℤ} {r s : ℤ} {L : ℕ}
    (h0 : f 0 = sqPt r (s + L)) (j : ℕ) : boundaryThen f r s L (L + j) = f j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [boundaryThen, add_zero, le_refl, ite_true, h0]
  · rw [boundaryThen, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem boundaryThen_adj {f : ℕ → ℤ × ℤ} {r s : ℤ} {L : ℕ}
    (hf : ∀ i, squareLattice.Adj (f i) (f (i + 1))) (hr : 0 < r)
    (h0 : f 0 = sqPt r (s + L)) (i : ℕ) :
    squareLattice.Adj (boundaryThen f r s L i) (boundaryThen f r s L (i + 1)) := by
  rcases lt_or_ge i L with hi | hi
  · rw [boundaryThen_arc _ _ _ hi.le, boundaryThen_arc _ _ _ hi,
      show (s + ((i + 1 : ℕ) : ℤ)) = s + i + 1 by omega]
    exact sqPt_adj hr _
  · obtain ⟨j, rfl⟩ : ∃ j, i = L + j := ⟨i - L, by omega⟩
    rw [boundaryThen_tail h0, show L + j + 1 = L + (j + 1) by omega, boundaryThen_tail h0]
    exact hf j

theorem boundaryThen_injective {f : ℕ → ℤ × ℤ} {r s : ℤ} {L : ℕ}
    (hf : Function.Injective f) (hr : 0 < r) (hL : (L : ℤ) < 8 * r)
    (hout : ∀ i, 0 < i → ¬ InClosedBox r (f i)) :
    Function.Injective (boundaryThen f r s L) := by
  intro i j he
  by_cases hi : i ≤ L <;> by_cases hj : j ≤ L
  · exact sqPt_injective_interval hr hL hi hj (by simpa only [boundaryThen, hi, hj, ite_true] using he)
  · rw [boundaryThen_arc _ _ _ hi, boundaryThen, ite_eq_right hj] at he
    exact False.elim (hout _ (by omega) (he ▸ (sqPt_mem hr _).1))
  · rw [boundaryThen, ite_eq_right hi, boundaryThen_arc _ _ _ hj] at he
    exact False.elim (hout _ (by omega) (he.symm ▸ (sqPt_mem hr _).1))
  · rw [boundaryThen, ite_eq_right hi, boundaryThen, ite_eq_right hj] at he
    have := hf he
    omega

theorem boundaryThen_inBox {f : ℕ → ℤ × ℤ} {r R s : ℤ} {L t : ℕ}
    (hr : 0 < r) (hrR : r < R) (hin : ∀ j < t, InBox R (f j)) :
    ∀ i < L + t, InBox R (boundaryThen f r s L i) := by
  intro i hi
  by_cases hiL : i ≤ L
  · rw [boundaryThen_arc _ _ _ hiL]
    exact inBox_of_inClosedBox hrR (sqPt_mem hr _).1
  · rw [boundaryThen, ite_eq_right hiL]
    exact hin _ (by omega)

theorem boundaryThen_intersection {a b : ℕ → ℤ × ℤ} {r s : ℤ} {L : ℕ}
    (hr : 0 < r) (hL : (L : ℤ) < 8 * r) (ha0 : a 0 = sqPt r s)
    (haout : ∀ i, 0 < i → ¬ InClosedBox r (a i))
    (hab : ∀ i j, a i ≠ b j) :
    ∀ i j, a i = boundaryThen b r s L j → j ≤ 0 := by
  intro i j he
  by_cases hj : j ≤ L
  · rw [boundaryThen_arc _ _ _ hj] at he
    have hi : i = 0 := by
      by_contra hi
      exact haout i (Nat.pos_of_ne_zero hi) (he.symm ▸ (sqPt_mem hr _).1)
    subst i
    rw [ha0] at he
    have := sqPt_injective_interval hr hL (i := 0) (Nat.zero_le L) hj (by simpa using he)
    omega
  · rw [boundaryThen, ite_eq_right hj] at he
    exact False.elim (hab i (j - L) he)

/-- An exterior neighbour is to the left of the clockwise boundary, including at corners. -/
theorem ccwSBtw_sqPt_outward {r : ℤ} (hr : 0 < r) (s : ℤ) {y : ℤ × ℤ}
    (hy : squareLattice.Adj (sqPt r s) y) (hout : ¬ InClosedBox r y) :
    CcwSBtw (sqPt r (s + 1) - sqPt r s) (y - sqPt r s)
      (sqPt r (s - 1) - sqPt r s) := by
  have hm := emod_bounds hr s
  have hp : sqPt r (s - 1) =
      sqPt0 r (if s % (8 * r) = 0 then 8 * r - 1 else s % (8 * r) - 1) := by
    by_cases h : s % (8 * r) = 0
    · rw [ite_eq_left h]
      rcases emod_add_one (show 1 < 8 * r by omega) (s - 1) with h' | ⟨h', -⟩
      · have hb := emod_bounds hr (s - 1)
        rw [sub_add_cancel, h] at h'
        omega
      · rw [sqPt, h']
    · rw [ite_eq_right h]
      exact sqPt_pred hr (by omega)
  rw [hp, sqPt_succ hr]
  rw [sqPt] at hy ⊢
  generalize s % (8 * r) = m at hm hy ⊢
  have hcases : m = 0 ∨ (0 < m ∧ m < 2 * r) ∨ m = 2 * r ∨
      (2 * r < m ∧ m < 4 * r) ∨ m = 4 * r ∨
      (4 * r < m ∧ m < 6 * r) ∨ m = 6 * r ∨ (6 * r < m ∧ m < 8 * r) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · have hz : m = 0 := h
    rw [ite_eq_left hz]
    rw [sqPt0_east (r := r) (m := m) (by omega)] at hy ⊢
    rw [sqPt0_east (r := r) (m := (m + 1)) (by omega), sqPt0_north (m := (8 * r - 1)) hr (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    by_cases hd : y.1 = r + 1
    · refine ccwSBtw_of_eq (i := 3) (j := 0) (k := 2) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
    · refine ccwSBtw_of_eq (i := 3) (j := 1) (k := 2) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_east (r := r) (m := m) (by omega)] at hy ⊢
    rw [sqPt0_east (r := r) (m := (m + 1)) (by omega), sqPt0_east (r := r) (m := (m - 1)) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    refine ccwSBtw_of_eq (i := 3) (j := 0) (k := 1) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_east (r := r) (m := m) (by omega)] at hy ⊢
    rw [sqPt0_south (r := r) (m := (m + 1)) (by omega) (by omega), sqPt0_east (r := r) (m := (m - 1)) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    by_cases hd : y.1 = r + 1
    · refine ccwSBtw_of_eq (i := 2) (j := 0) (k := 1) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
    · refine ccwSBtw_of_eq (i := 2) (j := 3) (k := 1) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_south (r := r) (m := m) (by omega) (by omega)] at hy ⊢
    rw [sqPt0_south (r := r) (m := (m + 1)) (by omega) (by omega), sqPt0_south (r := r) (m := (m - 1)) (by omega) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    refine ccwSBtw_of_eq (i := 2) (j := 3) (k := 0) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_south (r := r) (m := m) (by omega) (by omega)] at hy ⊢
    rw [sqPt0_west (m := (m + 1)) hr (by omega) (by omega), sqPt0_south (r := r) (m := (m - 1)) (by omega) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    by_cases hd : y.2 = -r - 1
    · refine ccwSBtw_of_eq (i := 1) (j := 3) (k := 0) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
    · refine ccwSBtw_of_eq (i := 1) (j := 2) (k := 0) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_west (m := m) hr (by omega) (by omega)] at hy ⊢
    rw [sqPt0_west (m := (m + 1)) hr (by omega) (by omega), sqPt0_west (m := (m - 1)) hr (by omega) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    refine ccwSBtw_of_eq (i := 1) (j := 2) (k := 3) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_west (m := m) hr (by omega) (by omega)] at hy ⊢
    rw [sqPt0_north (m := (m + 1)) hr (by omega), sqPt0_west (m := (m - 1)) hr (by omega) (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    by_cases hd : y.1 = -r - 1
    · refine ccwSBtw_of_eq (i := 0) (j := 2) (k := 3) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
    · refine ccwSBtw_of_eq (i := 0) (j := 1) (k := 3) ?_ ?_ ?_ (by decide) <;>
        ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [ite_eq_right (show m ≠ 0 by omega)]
    rw [sqPt0_north (m := m) hr (by omega)] at hy ⊢
    rw [sqPt0_north (m := (m + 1)) hr (by omega), sqPt0_north (m := (m - 1)) hr (by omega)]
    rw [squareLattice_adj_iff] at hy
    unfold InClosedBox at hout
    refine ccwSBtw_of_eq (i := 0) (j := 1) (k := 2) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp only [unitVec, Prod.fst_sub, Prod.snd_sub] <;> omega

end AhlbergHoffman.A2.PartC
