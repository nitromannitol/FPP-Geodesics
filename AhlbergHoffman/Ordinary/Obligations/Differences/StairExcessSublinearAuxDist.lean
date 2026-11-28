/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchangeAuxCost
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchange
public import AhlbergHoffman.Ordinary.Obligations.Differences.QuadrangleSumBound

/-!
# The real-valued side distance between staircase vertices

Auxiliary lemmas for the sublinear excess (7.2) (`ae_passageTimeIn_stair_excess_le`): the internal passage time in a
closed side `H` between any two vertices of the staircase is finite; the real-valued distance
`stairD ω a b H s t` between the vertices of indices `s`, `t` is therefore symmetric, vanishes on the diagonal and
satisfies the triangle and the quadrangle inequality, so the telescoping bound `sum_bound_of_quadrangle` applies to it.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairExcessSublinearAux

open SimpleGraph

/-- The real-valued internal passage time between the staircase vertices of indices `s` and `t` in the side `H`. -/
noncomputable def stairD (ω : Config) (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (s t : ℤ) : ℝ :=
  (passageTimeIn ω H (stairVertex a b s) (stairVertex a b t)).toReal

/-- The summand `V_{i,m}` of the telescoping bound, for a distance function `D` and a period `N`. -/
noncomputable def Vterm (D : ℤ → ℤ → ℝ) (N : ℤ) (i : ℤ) (m : ℕ) : ℝ :=
  (D (i * N) ((i + m) * N) - D ((i + 1) * N) ((i + m) * N)) -
    ⨅ h' : ℕ, (D (i * N) ((i + m) * N + h') - D ((i + 1) * N) ((i + m) * N + h'))

/-- The internal passage time satisfies the triangle inequality at every point of the set. -/
theorem passageTimeIn_triangle (ω : Config) (V : Set (ℤ × ℤ)) (x y z : ℤ × ℤ) :
    passageTimeIn ω V x z ≤ passageTimeIn ω V x y + passageTimeIn ω V y z := by
  have key : ∀ (p : grid.Walk x y) (q : grid.Walk y z), (∀ v ∈ p.support, v ∈ V) → (∀ v ∈ q.support, v ∈ V) →
      passageTimeIn ω V x z ≤ (walkCost ω p : ℝ≥0∞) + (walkCost ω q : ℝ≥0∞) := by
    intro p q hp hq
    have := passageTimeIn_le_walkCost ω (p.append q) (V := V) fun u hu => by
      rcases (Walk.mem_support_append_iff _ _).1 hu with hu | hu
      exacts [hp u hu, hq u hu]
    rwa [walkCost_append_aux, ENNReal.coe_add] at this
  show _ ≤ (⨅ (p : grid.Walk x y) (_ : ∀ v ∈ p.support, v ∈ V), (walkCost ω p : ℝ≥0∞)) +
    ⨅ (q : grid.Walk y z) (_ : ∀ v ∈ q.support, v ∈ V), (walkCost ω q : ℝ≥0∞)
  refine le_add_iInf_of_forall _ _ _ fun p q => ?_
  refine le_add_iInf_of_forall _ _ _ fun hp hq => ?_
  exact key p q hp hq

/-- The internal passage time from a point of `V` to itself is zero. -/
theorem passageTimeIn_self (ω : Config) {V : Set (ℤ × ℤ)} {x : ℤ × ℤ} (hx : x ∈ V) : passageTimeIn ω V x x = 0 := by
  refine le_antisymm ?_ bot_le
  have := passageTimeIn_le_walkCost ω (Walk.nil : grid.Walk x x) (V := V) fun v hv => by
    rw [Walk.support_nil, List.mem_singleton] at hv
    rwa [hv]
  simpa [walkCost] using this

/-- Every vertex of the staircase lies in each closed side. -/
theorem stairVertex_mem_side (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b)
    (k : ℤ) : stairVertex a b k ∈ H := by
  rcases hH with rfl | rfl
  · exact stairVertex_mem_stairUpper a b k
  · exact stairVertex_mem_stairLower a b k

/-- The internal passage time between consecutive staircase vertices is finite. -/
theorem passageTimeIn_stair_succ_lt_top (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (k : ℤ) :
    passageTimeIn ω H (stairVertex a b k) (stairVertex a b (k + 1)) < ⊤ := by
  have h := passageTimeIn_le_walkCost ω (Walk.cons (stairVertex_adj a b k) Walk.nil) (V := H) fun v hv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact stairVertex_mem_side a b hH k
    · exact stairVertex_mem_side a b hH (k + 1)
  exact lt_of_le_of_lt h ENNReal.coe_lt_top

/-- The internal passage time between any two staircase vertices is finite. -/
theorem passageTimeIn_stair_lt_top (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (s t : ℤ) :
    passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) < ⊤ := by
  have key : ∀ s t : ℤ, s ≤ t → passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) < ⊤ := by
    intro s t hst
    induction t, hst using Int.leInduction with
    | base => rw [passageTimeIn_self ω (stairVertex_mem_side a b hH s)]; exact ENNReal.zero_lt_top
    | succ t _ ih =>
      exact lt_of_le_of_lt (passageTimeIn_triangle ω H _ (stairVertex a b t) _)
        (ENNReal.add_lt_top.2 ⟨ih, passageTimeIn_stair_succ_lt_top ω a b hH t⟩)
  rcases le_total s t with h | h
  · exact key s t h
  · rw [passageTimeIn_comm]
    exact key t s h

theorem stairD_nonneg (ω : Config) (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (s t : ℤ) : 0 ≤ stairD ω a b H s t :=
  ENNReal.toReal_nonneg

theorem stairD_self (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b)
    (s : ℤ) : stairD ω a b H s s = 0 := by
  simp only [stairD, passageTimeIn_self ω (stairVertex_mem_side a b hH s), ENNReal.toReal_zero]

theorem stairD_comm (ω : Config) (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (s t : ℤ) :
    stairD ω a b H s t = stairD ω a b H t s := by
  simp only [stairD, passageTimeIn_comm ω H (stairVertex a b s)]

theorem stairD_triangle (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (s t u : ℤ) :
    stairD ω a b H s u ≤ stairD ω a b H s t + stairD ω a b H t u := by
  have h1 := passageTimeIn_stair_lt_top ω a b hH s t
  have h2 := passageTimeIn_stair_lt_top ω a b hH t u
  have h := passageTimeIn_triangle ω H (stairVertex a b s) (stairVertex a b t) (stairVertex a b u)
  unfold stairD
  rw [← ENNReal.toReal_add h1.ne h2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.ne, h2.ne⟩) h

theorem stairD_quad (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (s t u v : ℤ) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    stairD ω a b H s v + stairD ω a b H t u ≤ stairD ω a b H s u + stairD ω a b H t v := by
  have h1 := passageTimeIn_stair_lt_top ω a b hH s u
  have h2 := passageTimeIn_stair_lt_top ω a b hH t v
  have h3 := passageTimeIn_stair_lt_top ω a b hH s v
  have h4 := passageTimeIn_stair_lt_top ω a b hH t u
  have h := passageTimeIn_stair_exchange ω a b hb hH hst htu huv
  unfold stairD
  rw [← ENNReal.toReal_add h3.ne h4.ne, ← ENNReal.toReal_add h1.ne h2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.ne, h2.ne⟩) h

/-- The period `4a + 4b` of the staircase as a positive natural number. -/
def periodPNat (a : ℕ+) (b : ℕ) : ℕ+ := ⟨4 * a + 4 * b, by have := a.pos; omega⟩

theorem periodPNat_cast (a : ℕ+) (b : ℕ) : (((periodPNat a b : ℕ+) : ℕ) : ℤ) = 4 * a + 4 * b := by
  simp [periodPNat]

/-- The telescoping bound (7.2) for the side distances of the staircase. -/
theorem stairD_sum_bound (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (h : ℤ) (hh : 0 ≤ h) :
    stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) 0 + stairD ω a b H 0 h -
        stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) h ≤
      ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), Vterm (stairD ω a b H) (4 * a + 4 * b) i m +
        2 * ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1),
          stairD ω a b H (i * (4 * a + 4 * b)) ((i + 1) * (4 * a + 4 * b)) := by
  have := sum_bound_of_quadrangle (periodPNat a b) (stairD ω a b H) (stairD_self ω a b hH) (stairD_comm ω a b H)
    (stairD_triangle ω a b hH) (stairD_quad ω a b hb hH) m k hm hmk h hh
  rw [periodPNat_cast] at this
  exact this

end AhlbergHoffman.Ordinary.StairExcessSublinearAux
