/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Infra.Planar.LineWinding

/-!
# Helper lemmas: the staircase is a line whose closed sides are its sides

Source: Part I, Section 7.

The vertex `stairVertex a b k` has coordinate sum `k`, which gives injectivity, the adjacency
statement and the finiteness of the columns. Every site of a column segment is a staircase vertex,
and the sites just above (below) the segment of a column are left (right) neighbours of the line at
the top (bottom) of that segment. A vertical walk down (up) the column therefore puts every site
strictly above (below) the segment on the left (right) of the line, and the Jordan theorem for
lines gives the converse inclusions.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary

variable (a : ℕ+) (b : ℕ)

/-- The vertex of index `k` of the staircase has coordinate sum `k`. -/
theorem stairVertex_sum (k : ℤ) : (stairVertex a b k).1 + (stairVertex a b k).2 = k := by
  have ha := a.pos
  obtain ⟨j, r, h0, h1, rfl⟩ := exists_stairIndex_decomp a b k
  have e : j * (4 * (a : ℤ) + 4 * b) = j * (4 * a) + j * (4 * b) := by ring
  rw [stairVertex_mul_add a b j r h0 h1]
  split_ifs <;> dsimp only <;> omega

/-- The staircase is injective. -/
theorem stairVertex_injective : Function.Injective (stairVertex a b) := fun m n h => by
  have h1 := stairVertex_sum a b m
  have h2 := stairVertex_sum a b n
  rw [h] at h1
  omega

/-- The staircase is a line of the square lattice. -/
theorem stairVertex_isLine : Planar.IsLine Planar.squareLattice (stairVertex a b) where
  adj n := by
    have := stairVertex_adj a b n
    rwa [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm] at this
  injective := stairVertex_injective a b

/-- The staircase meets each column finitely often. -/
theorem stairVertex_columnFinite : Planar.ColumnFinite (stairVertex a b) := by
  intro M
  refine (Set.finite_Icc (M + stairMin a b M) (M + stairMax a b M)).subset ?_
  intro n hn
  have hn' : (stairVertex a b n).1 = M := hn
  have h1 := stairVertex_sum a b n
  have h2 := stairVertex_mem a b n
  rw [hn'] at h1 h2
  constructor <;> omega

/-- Two vertices of the staircase adjacent in the lattice have consecutive indices. -/
theorem eq_succ_or_eq_succ_of_adj {m n : ℤ}
    (h : Planar.squareLattice.Adj (stairVertex a b m) (stairVertex a b n)) :
    n = m + 1 ∨ m = n + 1 := by
  rw [Planar.squareLattice_adj_iff] at h
  have h1 := stairVertex_sum a b m
  have h2 := stairVertex_sum a b n
  omega

/-- Every site of the vertical segment of a column is the staircase vertex of index `x + y`. -/
theorem stairVertex_add_eq {x y : ℤ} (h1 : stairMin a b x ≤ y) (h2 : y ≤ stairMax a b x) :
    stairVertex a b (x + y) = (x, y) := by
  have ha := a.pos
  obtain ⟨j, c, hc0, hc1, rfl⟩ : ∃ j c : ℤ, 0 ≤ c ∧ c < 4 * a ∧ x = j * (4 * a) + c := by
    have hN : 0 < 4 * (a : ℤ) := by omega
    refine ⟨x / (4 * a), x % (4 * a), Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, ?_⟩
    have h := Int.mul_ediv_add_emod x (4 * a)
    rw [mul_comm] at h
    exact h.symm
  rw [stairMin_mul_add a b j c hc0 hc1] at h1
  rw [stairMax_mul_add a b j c hc0 hc1] at h2
  have hk : j * (4 * a) + c + y = j * (4 * a + 4 * b) + (c + y - j * (4 * b)) := by ring
  have e : j * (4 * (a : ℤ) + 4 * b) = j * (4 * a) + j * (4 * b) := by ring
  rw [hk]
  split_ifs at h1 h2
  all_goals first
    | (exfalso; omega)
    | (rw [stairVertex_mul_add a b j _ (by omega) (by omega)]
       split_ifs <;> simp only [Prod.mk.injEq] <;> omega)

/-- The vertex following the top of a column segment lies one column to the right. -/
theorem stairVertex_succ_top (x : ℤ) :
    stairVertex a b (x + stairMax a b x + 1) = (x + 1, stairMax a b x) := by
  have e := stairVertex_add_eq a b (stairMin_le_stairMax a b x) le_rfl
  have hadj := stairVertex_adj a b (x + stairMax a b x)
  rw [e] at hadj
  have hs := stairVertex_sum a b (x + stairMax a b x + 1)
  have hm := stairVertex_mem a b (x + stairMax a b x + 1)
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm,
    Planar.squareLattice_adj_iff] at hadj
  generalize stairVertex a b (x + stairMax a b x + 1) = P at hadj hs hm ⊢
  obtain ⟨p, q⟩ := P
  simp only [Prod.ext_iff] at hadj hs hm ⊢
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> omega

/-- The vertex preceding the top of a column segment lies one column to the left or one site below. -/
theorem stairVertex_pred_top (x : ℤ) :
    stairVertex a b (x + stairMax a b x - 1) = (x - 1, stairMax a b x) ∨
      stairVertex a b (x + stairMax a b x - 1) = (x, stairMax a b x - 1) := by
  have e := stairVertex_add_eq a b (stairMin_le_stairMax a b x) le_rfl
  have hadj := stairVertex_adj a b (x + stairMax a b x - 1)
  rw [sub_add_cancel, e] at hadj
  have hs := stairVertex_sum a b (x + stairMax a b x - 1)
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm,
    Planar.squareLattice_adj_iff] at hadj
  generalize stairVertex a b (x + stairMax a b x - 1) = P at hadj hs ⊢
  obtain ⟨p, q⟩ := P
  simp only [Prod.ext_iff] at hadj hs ⊢
  omega

/-- The vertex preceding the bottom of a column segment lies one column to the left. -/
theorem stairVertex_pred_bot (x : ℤ) :
    stairVertex a b (x + stairMin a b x - 1) = (x - 1, stairMin a b x) := by
  have e := stairVertex_add_eq a b le_rfl (stairMin_le_stairMax a b x)
  have hadj := stairVertex_adj a b (x + stairMin a b x - 1)
  rw [sub_add_cancel, e] at hadj
  have hs := stairVertex_sum a b (x + stairMin a b x - 1)
  have hm := stairVertex_mem a b (x + stairMin a b x - 1)
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm,
    Planar.squareLattice_adj_iff] at hadj
  generalize stairVertex a b (x + stairMin a b x - 1) = P at hadj hs hm ⊢
  obtain ⟨p, q⟩ := P
  simp only [Prod.ext_iff] at hadj hs hm ⊢
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> omega

/-- The vertex following the bottom of a column segment lies one column to the right or one site
above. -/
theorem stairVertex_succ_bot (x : ℤ) :
    stairVertex a b (x + stairMin a b x + 1) = (x + 1, stairMin a b x) ∨
      stairVertex a b (x + stairMin a b x + 1) = (x, stairMin a b x + 1) := by
  have e := stairVertex_add_eq a b le_rfl (stairMin_le_stairMax a b x)
  have hadj := stairVertex_adj a b (x + stairMin a b x)
  rw [e] at hadj
  have hs := stairVertex_sum a b (x + stairMin a b x + 1)
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm,
    Planar.squareLattice_adj_iff] at hadj
  generalize stairVertex a b (x + stairMin a b x + 1) = P at hadj hs ⊢
  obtain ⟨p, q⟩ := P
  simp only [Prod.ext_iff] at hadj hs ⊢
  omega

/-- The site just above the top of a column segment is a left neighbour of the staircase there. -/
theorem isLeftNeighbor_stair_top (x : ℤ) :
    Planar.IsLeftNeighbor (stairVertex a b) (x + stairMax a b x) (x, stairMax a b x + 1) := by
  have e := stairVertex_add_eq a b (stairMin_le_stairMax a b x) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact Planar.adj_add_one_snd (x, stairMax a b x)
  · rintro ⟨m, hm⟩
    have := (stairVertex_mem a b m).2
    rw [hm] at this
    simp only at this
    omega
  · have h1 : ((x + 1, stairMax a b x) : ℤ × ℤ) - (x, stairMax a b x) = (1, 0) := by
      ext <;> simp
    have h2 : ((x, stairMax a b x + 1) : ℤ × ℤ) - (x, stairMax a b x) = (0, 1) := by
      ext <;> simp
    rw [e, stairVertex_succ_top, h1, h2]
    rcases stairVertex_pred_top a b x with h | h <;> rw [h]
    · have h3 : ((x - 1, stairMax a b x) : ℤ × ℤ) - (x, stairMax a b x) = (-1, 0) := by
        ext <;> simp
      rw [h3]
      decide
    · have h3 : ((x, stairMax a b x - 1) : ℤ × ℤ) - (x, stairMax a b x) = (0, -1) := by
        ext <;> simp
      rw [h3]
      decide

/-- The site just below the bottom of a column segment is a right neighbour of the staircase there. -/
theorem isRightNeighbor_stair_bot (x : ℤ) :
    Planar.IsRightNeighbor (stairVertex a b) (x + stairMin a b x) (x, stairMin a b x - 1) := by
  have e := stairVertex_add_eq a b le_rfl (stairMin_le_stairMax a b x)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Planar.squareLattice_adj_iff]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro ⟨m, hm⟩
    have := (stairVertex_mem a b m).1
    rw [hm] at this
    simp only at this
    omega
  · have h1 : ((x - 1, stairMin a b x) : ℤ × ℤ) - (x, stairMin a b x) = (-1, 0) := by
      ext <;> simp
    have h2 : ((x, stairMin a b x - 1) : ℤ × ℤ) - (x, stairMin a b x) = (0, -1) := by
      ext <;> simp
    rw [e, stairVertex_pred_bot, h1, h2]
    rcases stairVertex_succ_bot a b x with h | h <;> rw [h]
    · have h3 : ((x + 1, stairMin a b x) : ℤ × ℤ) - (x, stairMin a b x) = (1, 0) := by
        ext <;> simp
      rw [h3]
      decide
    · have h3 : ((x, stairMin a b x + 1) : ℤ × ℤ) - (x, stairMin a b x) = (0, 1) := by
        ext <;> simp
      rw [h3]
      decide

/-- A site strictly above the segment of its column is on the left of the staircase. -/
theorem isLeftOf_of_stairMax_lt {z : ℤ × ℤ} (hz : stairMax a b z.1 < z.2) :
    Planar.IsLeftOf (stairVertex a b) z := by
  obtain ⟨x, y⟩ := z
  simp only at hz
  refine ⟨x + stairMax a b x, (x, stairMax a b x + 1), isLeftNeighbor_stair_top a b x,
    Planar.vWalk x y (stairMax a b x + 1), ?_⟩
  intro v hv ⟨m, hm⟩
  obtain ⟨h1, h3⟩ := Planar.mem_support_vWalk hv
  have h2 := (stairVertex_mem a b m).2
  rw [hm, h1] at h2
  omega

/-- A site strictly below the segment of its column is on the right of the staircase. -/
theorem isRightOf_of_lt_stairMin {z : ℤ × ℤ} (hz : z.2 < stairMin a b z.1) :
    Planar.IsRightOf (stairVertex a b) z := by
  obtain ⟨x, y⟩ := z
  simp only at hz
  refine ⟨x + stairMin a b x, (x, stairMin a b x - 1), isRightNeighbor_stair_bot a b x,
    Planar.vWalk x y (stairMin a b x - 1), ?_⟩
  intro v hv ⟨m, hm⟩
  obtain ⟨h1, h3⟩ := Planar.mem_support_vWalk hv
  have h2 := (stairVertex_mem a b m).1
  rw [hm, h1] at h2
  omega

/-- The closed upper side is the staircase together with the sites to its left. -/
theorem stairUpper_eq_range_union :
    stairUpper a b = Set.range (stairVertex a b) ∪ {z | Planar.IsLeftOf (stairVertex a b) z} := by
  have hℓ := stairVertex_isLine a b
  have hc := stairVertex_columnFinite a b
  ext z
  constructor
  · intro h
    have h' : stairMin a b z.1 ≤ z.2 := h
    by_cases h2 : z.2 ≤ stairMax a b z.1
    · exact Or.inl ⟨z.1 + z.2, stairVertex_add_eq a b h' h2⟩
    · exact Or.inr (isLeftOf_of_stairMax_lt a b (not_le.1 h2))
  · rintro (⟨k, rfl⟩ | h)
    · exact stairVertex_mem_stairUpper a b k
    · by_contra hlt
      exact Planar.not_isLeftOf_and_isRightOf hℓ hc z
        ⟨h, isRightOf_of_lt_stairMin a b (not_le.1 hlt)⟩

/-- The closed lower side is the staircase together with the sites to its right. -/
theorem stairLower_eq_range_union :
    stairLower a b = Set.range (stairVertex a b) ∪ {z | Planar.IsRightOf (stairVertex a b) z} := by
  have hℓ := stairVertex_isLine a b
  have hc := stairVertex_columnFinite a b
  ext z
  constructor
  · intro h
    have h' : z.2 ≤ stairMax a b z.1 := h
    by_cases h2 : stairMin a b z.1 ≤ z.2
    · exact Or.inl ⟨z.1 + z.2, stairVertex_add_eq a b h2 h'⟩
    · exact Or.inr (isRightOf_of_lt_stairMin a b (not_le.1 h2))
  · rintro (⟨k, rfl⟩ | h)
    · exact stairVertex_mem_stairLower a b k
    · by_contra hlt
      exact Planar.not_isLeftOf_and_isRightOf hℓ hc z
        ⟨isLeftOf_of_stairMax_lt a b (not_le.1 hlt), h⟩

end AhlbergHoffman.Ordinary
