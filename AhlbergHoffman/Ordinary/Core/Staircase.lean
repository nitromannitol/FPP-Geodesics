/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Rational staircases, their closed sides, and internal passage times

Source: Part I, Section 7: "After a signed permutation write a prescribed rational
direction as that of `q = (a, b)`, `a ≥ 1`, `0 ≤ b ≤ a`. Put `Q = 4q`, `w_j = jQ`. Between `w_j` and `w_{j+1}` take
`2a` steps east, `4b` north, and `2a` east. Their periodic union `W` is ordered from left to right, counting every
vertical step in the path order. Its two closed sides include their boundary edges. Fix one side `H` and write `D` for
its ordinary internal passage time."

Here the staircase of `q = (a, b)` (with `a ≥ 1` as a positive natural number) is described in two ways: by its vertex
sequence `stairVertex a b : ℤ → ℤ × ℤ` in path order (period `4a + 4b` steps, `stairVertex a b (j (4a + 4b)) = j Q`),
and column by column by its lowest and highest heights `stairMin`, `stairMax` (the staircase occupies a vertical segment
in the columns `x ≡ 2a (mod 4a)` and a single site in every other column). The closed upper side is the set of sites on
or above the staircase, the closed lower side the set on or below it; a side graph is the subgraph of `ℤ²` induced on a
side, which contains the staircase edges.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- The vertex of index `k` of the staircase of `q = (a, b)` in path order (Part I, Section 7): within the period starting
at `w_j = j (4a, 4b)`, first `2a` steps east, then `4b` steps north, then `2a` steps east. -/
def stairVertex (a : ℕ+) (b : ℕ) (k : ℤ) : ℤ × ℤ :=
  let N : ℤ := 4 * a + 4 * b
  let j := k / N
  let r := k % N
  if r ≤ 2 * a then (j * (4 * a) + r, j * (4 * b))
  else if r ≤ 2 * a + 4 * b then (j * (4 * a) + 2 * a, j * (4 * b) + (r - 2 * a))
  else (j * (4 * a) + r - 4 * b, j * (4 * b) + 4 * b)

/-- The lowest height of the staircase of `q = (a, b)` in the column `x` (Part I, Section 7). -/
def stairMin (a : ℕ+) (b : ℕ) (x : ℤ) : ℤ :=
  x / (4 * a) * (4 * b) + if x % (4 * a) ≤ 2 * a then (0 : ℤ) else 4 * (b : ℤ)

/-- The highest height of the staircase of `q = (a, b)` in the column `x` (Part I, Section 7). -/
def stairMax (a : ℕ+) (b : ℕ) (x : ℤ) : ℤ :=
  x / (4 * a) * (4 * b) + if x % (4 * a) < 2 * a then (0 : ℤ) else 4 * (b : ℤ)

/-- The closed upper side of the staircase of `q = (a, b)`: the sites on or above it (Part I, Section 7). -/
def stairUpper (a : ℕ+) (b : ℕ) : Set (ℤ × ℤ) :=
  {v | stairMin a b v.1 ≤ v.2}

/-- The closed lower side of the staircase of `q = (a, b)`: the sites on or below it (Part I, Section 7). -/
def stairLower (a : ℕ+) (b : ℕ) : Set (ℤ × ℤ) :=
  {v | v.2 ≤ stairMax a b v.1}

/-- **Internal passage time** in a set of sites `V` (Part I, Section 7, "ordinary internal passage time" `D` of a side):
the infimum of the costs of the walks from `x` to `y` all of whose vertices lie in `V`, valued in `[0, ∞]` (it is
`∞` exactly when no such walk exists). -/
noncomputable def passageTimeIn (ω : Config) (V : Set (ℤ × ℤ)) (x y : ℤ × ℤ) : ℝ≥0∞ :=
  ⨅ (p : grid.Walk x y) (_ : ∀ v ∈ p.support, v ∈ V), (walkCost ω p : ℝ≥0∞)

/-- The lowest height of a column is at most its highest height. -/
theorem stairMin_le_stairMax (a : ℕ+) (b : ℕ) (x : ℤ) : stairMin a b x ≤ stairMax a b x := by
  unfold stairMin stairMax
  split_ifs <;> omega

/-- Every vertex `j N + r` with `0 ≤ r < N` (`N = 4a + 4b`) of the staircase is given by the three-branch formula. -/
theorem stairVertex_mul_add (a : ℕ+) (b : ℕ) (j r : ℤ) (h0 : 0 ≤ r) (h1 : r < 4 * a + 4 * b) :
    stairVertex a b (j * (4 * a + 4 * b) + r) =
      if r ≤ 2 * a then (j * (4 * a) + r, j * (4 * b))
      else if r ≤ 2 * a + 4 * b then (j * (4 * a) + 2 * a, j * (4 * b) + (r - 2 * a))
      else (j * (4 * a) + r - 4 * b, j * (4 * b) + 4 * b) := by
  have hN : (4 * (a : ℤ) + 4 * b) ≠ 0 := by have := a.pos; omega
  have hdiv : (j * (4 * a + 4 * b) + r) / (4 * a + 4 * b) = j := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hN, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  have hmod : (j * (4 * a + 4 * b) + r) % (4 * a + 4 * b) = r := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  simp only [stairVertex, hdiv, hmod]

/-- The lowest height of the column `j (4a) + c`, `0 ≤ c < 4a`, of the staircase. -/
theorem stairMin_mul_add (a : ℕ+) (b : ℕ) (j c : ℤ) (h0 : 0 ≤ c) (h1 : c < 4 * a) :
    stairMin a b (j * (4 * a) + c) = j * (4 * b) + if c ≤ 2 * a then (0 : ℤ) else 4 * (b : ℤ) := by
  have hN : (4 * (a : ℤ)) ≠ 0 := by have := a.pos; omega
  have hdiv : (j * (4 * a) + c) / (4 * a) = j := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hN, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  have hmod : (j * (4 * a) + c) % (4 * a) = c := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  simp only [stairMin, hdiv, hmod]

/-- The highest height of the column `j (4a) + c`, `0 ≤ c < 4a`, of the staircase. -/
theorem stairMax_mul_add (a : ℕ+) (b : ℕ) (j c : ℤ) (h0 : 0 ≤ c) (h1 : c < 4 * a) :
    stairMax a b (j * (4 * a) + c) = j * (4 * b) + if c < 2 * a then (0 : ℤ) else 4 * (b : ℤ) := by
  have hN : (4 * (a : ℤ)) ≠ 0 := by have := a.pos; omega
  have hdiv : (j * (4 * a) + c) / (4 * a) = j := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hN, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  have hmod : (j * (4 * a) + c) % (4 * a) = c := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  simp only [stairMax, hdiv, hmod]

/-- Every index `k` is `j N + r` with `0 ≤ r < N`, `N = 4a + 4b` the period of the staircase. -/
theorem exists_stairIndex_decomp (a : ℕ+) (b : ℕ) (k : ℤ) :
    ∃ j r : ℤ, 0 ≤ r ∧ r < 4 * a + 4 * b ∧ k = j * (4 * a + 4 * b) + r := by
  have hN : 0 < 4 * (a : ℤ) + 4 * b := by have := a.pos; omega
  refine ⟨k / (4 * a + 4 * b), k % (4 * a + 4 * b), Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, ?_⟩
  have h := Int.mul_ediv_add_emod k (4 * a + 4 * b)
  rw [mul_comm] at h
  exact h.symm

/-- The vertex of index `j (4a + 4b)` is `j Q = j (4a, 4b)` (Part I, Section 7). -/
theorem stairVertex_period (a : ℕ+) (b : ℕ) (j : ℤ) :
    stairVertex a b (j * (4 * a + 4 * b)) = (j * (4 * a), j * (4 * b)) := by
  have hN : 0 < 4 * (a : ℤ) + 4 * b := by have := a.pos; omega
  have h := stairVertex_mul_add a b j 0 le_rfl hN
  rw [add_zero] at h
  have h2 : (0 : ℤ) ≤ 2 * a := by omega
  rw [h]
  simp [h2]

/-- Consecutive vertices of the staircase are adjacent in the grid. -/
theorem stairVertex_adj (a : ℕ+) (b : ℕ) (k : ℤ) : grid.Adj (stairVertex a b k) (stairVertex a b (k + 1)) := by
  have ha := a.pos
  obtain ⟨j, r, h0, h1, rfl⟩ := exists_stairIndex_decomp a b k
  have e1 : (j + 1) * (4 * (a : ℤ)) = j * (4 * a) + 4 * a := by ring
  have e2 : (j + 1) * (4 * (b : ℤ)) = j * (4 * b) + 4 * b := by ring
  rw [stairVertex_mul_add a b j r h0 h1]
  rcases lt_or_ge (r + 1) (4 * a + 4 * b) with h | h
  · rw [show j * (4 * a + 4 * b) + r + 1 = j * (4 * a + 4 * b) + (r + 1) by ring,
      stairVertex_mul_add a b j (r + 1) (by omega) h]
    split_ifs <;> simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;>
      omega
  · have hr : r + 1 = 4 * a + 4 * b := by omega
    rw [show j * (4 * a + 4 * b) + r + 1 = (j + 1) * (4 * a + 4 * b) + 0 by linear_combination hr,
      stairVertex_mul_add a b (j + 1) 0 le_rfl (by omega)]
    split_ifs <;> simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;>
      omega

/-- Every vertex of the staircase lies in the vertical segment of its column. -/
theorem stairVertex_mem (a : ℕ+) (b : ℕ) (k : ℤ) :
    stairMin a b (stairVertex a b k).1 ≤ (stairVertex a b k).2 ∧
      (stairVertex a b k).2 ≤ stairMax a b (stairVertex a b k).1 := by
  have ha := a.pos
  obtain ⟨j, r, h0, h1, rfl⟩ := exists_stairIndex_decomp a b k
  rw [stairVertex_mul_add a b j r h0 h1]
  split_ifs with h2 h3
  · dsimp only
    rw [stairMin_mul_add a b j r h0 (by omega), stairMax_mul_add a b j r h0 (by omega)]
    split_ifs <;> omega
  · dsimp only
    rw [stairMin_mul_add a b j (2 * a) (by omega) (by omega), stairMax_mul_add a b j (2 * a) (by omega) (by omega)]
    split_ifs <;> omega
  · dsimp only
    rw [add_sub_assoc, stairMin_mul_add a b j (r - 4 * b) (by omega) (by omega),
      stairMax_mul_add a b j (r - 4 * b) (by omega) (by omega)]
    split_ifs <;> omega

/-- Every vertex of the staircase lies in the closed upper side. -/
theorem stairVertex_mem_stairUpper (a : ℕ+) (b : ℕ) (k : ℤ) : stairVertex a b k ∈ stairUpper a b :=
  (stairVertex_mem a b k).1

/-- Every vertex of the staircase lies in the closed lower side. -/
theorem stairVertex_mem_stairLower (a : ℕ+) (b : ℕ) (k : ℤ) : stairVertex a b k ∈ stairLower a b :=
  (stairVertex_mem a b k).2

/-- The internal passage time is at most the cost of any walk inside the set. -/
theorem passageTimeIn_le_walkCost (ω : Config) {V : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (p : grid.Walk x y)
    (hp : ∀ v ∈ p.support, v ∈ V) : passageTimeIn ω V x y ≤ (walkCost ω p : ℝ≥0∞) :=
  iInf₂_le p hp

/-- The passage time is at most the internal passage time in any set of sites. -/
theorem passageTime_le_passageTimeIn (ω : Config) (V : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (passageTime ω x y : ℝ≥0∞) ≤ passageTimeIn ω V x y :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) p)

/-- The internal passage time is antitone in the set of sites. -/
theorem passageTimeIn_anti (ω : Config) {V V' : Set (ℤ × ℤ)} (h : V ⊆ V') (x y : ℤ × ℤ) :
    passageTimeIn ω V' x y ≤ passageTimeIn ω V x y :=
  le_iInf₂ fun p hp => passageTimeIn_le_walkCost ω p fun v hv => h (hp v hv)

/-- The internal passage time in the whole lattice is the passage time. -/
theorem passageTimeIn_univ (ω : Config) (x y : ℤ × ℤ) :
    passageTimeIn ω Set.univ x y = passageTime ω x y := by
  have hconn : grid.Connected := by
    rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm]
    exact Planar.squareLattice_connected
  have : Nonempty (grid.Walk x y) := hconn.preconnected x y
  refine le_antisymm ?_ (passageTime_le_passageTimeIn ω _ x y)
  unfold passageTime
  rw [Monotone.map_ciInf_of_continuousAt ENNReal.continuous_coe.continuousAt ENNReal.coe_mono
    (OrderBot.bddBelow _)]
  exact le_iInf fun p => passageTimeIn_le_walkCost ω p fun _ _ => Set.mem_univ _

end AhlbergHoffman.Ordinary
