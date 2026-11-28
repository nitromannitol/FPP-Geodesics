/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSidesAuxGeometry

/-!
# Helper lemmas for the wall estimate: the staircase separates its two sides

Source: Part I, Section 7.

The lowest height of column `x + 1` is the highest height of column `x`, so a site strictly above the
staircase is never adjacent to a site strictly below it. Hence a lattice step leaving a closed side
starts on the staircase.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.StairWallExcessAux

variable (a : ℕ+) (b : ℕ)

/-- The lowest height of column `x + 1` is the highest height of column `x`. -/
theorem stairMin_succ (x : ℤ) : stairMin a b (x + 1) = stairMax a b x := by
  have ha := a.pos
  obtain ⟨j, c, hc0, hc1, rfl⟩ : ∃ j c : ℤ, 0 ≤ c ∧ c < 4 * a ∧ x = j * (4 * a) + c := by
    have hN : 0 < 4 * (a : ℤ) := by omega
    refine ⟨x / (4 * a), x % (4 * a), Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, ?_⟩
    have h := Int.mul_ediv_add_emod x (4 * a)
    rw [mul_comm] at h
    exact h.symm
  have e2 : (j + 1) * (4 * (b : ℤ)) = j * (4 * b) + 4 * b := by ring
  by_cases hc : c + 1 < 4 * a
  · rw [show j * (4 * (a : ℤ)) + c + 1 = j * (4 * a) + (c + 1) by ring,
      stairMin_mul_add a b j (c + 1) (by omega) hc, stairMax_mul_add a b j c hc0 hc1]
    split_ifs <;> omega
  · have hc' : c + 1 = 4 * a := by omega
    rw [show j * (4 * (a : ℤ)) + c + 1 = (j + 1) * (4 * a) + 0 by linear_combination hc',
      stairMin_mul_add a b (j + 1) 0 le_rfl (by omega), stairMax_mul_add a b j c hc0 hc1]
    split_ifs <;> omega

/-- No site strictly above the staircase is adjacent to a site strictly below it. -/
theorem false_of_adj_of_stairMax_lt_of_lt_stairMin {u v : ℤ × ℤ} (huv : grid.Adj u v)
    (hu : stairMax a b u.1 < u.2) (hv : v.2 < stairMin a b v.1) : False := by
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm,
    Planar.squareLattice_adj_iff] at huv
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only at hu hv huv
  have h1 := stairMin_le_stairMax a b u1
  have h2 := stairMin_le_stairMax a b v1
  rcases huv with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := stairMin_succ a b u1
    rw [← h3] at this
    omega
  · subst h3
    omega
  · have := stairMin_succ a b v1
    rw [show v1 + 1 = u1 by omega] at this
    omega
  · subst h3
    omega

/-- Every site lies in the closed upper side or in the closed lower side. -/
theorem mem_stairUpper_or_mem_stairLower (z : ℤ × ℤ) : z ∈ stairUpper a b ∨ z ∈ stairLower a b := by
  by_cases h : stairMin a b z.1 ≤ z.2
  · exact Or.inl h
  · right
    have := stairMin_le_stairMax a b z.1
    show z.2 ≤ stairMax a b z.1
    omega

/-- A lattice step from a closed side `H` to a site outside `H` starts on the staircase. -/
theorem exists_stairVertex_of_adj_of_mem_of_not_mem {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) {x x' : ℤ × ℤ} (hadj : grid.Adj x x')
    (hx : x ∈ H) (hx' : x' ∉ H) : ∃ k : ℤ, x = stairVertex a b k := by
  have key : stairMin a b x.1 ≤ x.2 ∧ x.2 ≤ stairMax a b x.1 := by
    rcases hH with rfl | rfl
    · refine ⟨hx, ?_⟩
      by_contra hlt
      exact false_of_adj_of_stairMax_lt_of_lt_stairMin a b hadj (not_le.1 hlt)
        (not_le.1 (show ¬ stairMin a b x'.1 ≤ x'.2 from hx'))
    · refine ⟨?_, hx⟩
      by_contra hlt
      exact false_of_adj_of_stairMax_lt_of_lt_stairMin a b hadj.symm
        (not_le.1 (show ¬ x'.2 ≤ stairMax a b x'.1 from hx')) (not_le.1 hlt)
  exact ⟨x.1 + x.2, (stairVertex_add_eq a b key.1 key.2).symm⟩

end AhlbergHoffman.Ordinary.StairWallExcessAux
