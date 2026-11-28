/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchangeAuxCost
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairWallExcessAuxGeometry

/-!
# Helper lemmas for the wall estimate: every walk from a negative to a nonnegative wall vertex

Source: Part I, Section 7.

Fix `λ ∈ [0, 1)` and constants for which the one-sided bound holds on both closed sides. Every walk `γ` from
a negative wall vertex `w_s` to a wall vertex `w_t`, `t ≥ 0`, costs at least
`λ T(w_s, 0) + T(0, w_t) - C`. The proof follows `γ` step by step, keeping the walk `α` travelled since the last
wall vertex `w_m` of negative index. While `γ` stays in the closed side `H` of `α`, extend `α`. A step leaving `H`
starts on the staircase; restart there, using the triangle inequality at that vertex. At a wall vertex of
nonnegative index the one-sided bound for `α` and the triangle inequality for the rest of `γ` finish the proof.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairWallExcessAux

open SimpleGraph

/-- The one-sided bound of a closed side `H` of the staircase of `q = (a, b)` with the constants `lam` and `C`. -/
def OneSided (ω : Config) (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (lam C : ℝ) : Prop :=
  ∀ s t : ℤ, s < 0 → 0 ≤ t →
    ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) +
        lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C) ≤
      passageTimeIn ω H (stairVertex a b s) (stairVertex a b t)

/-- The one-sided bound is monotone in the constant. -/
theorem OneSided.mono {ω : Config} {a : ℕ+} {b : ℕ} {H : Set (ℤ × ℤ)} {lam C C' : ℝ}
    (h : OneSided ω a b H lam C) (hC : C ≤ C') : OneSided ω a b H lam C' := fun s t hs ht =>
  (ENNReal.ofReal_le_ofReal (by linarith)).trans (h s t hs ht)

/-- The triangle inequality for passage times, in the reals. -/
theorem passageTime_triangle_real (ω : Config) (u v w : ℤ × ℤ) :
    (passageTime ω u w : ℝ) ≤ passageTime ω u v + passageTime ω v w := by
  exact_mod_cast Shape.passageTime_triangle ω u v w

/-- The passage time is at most the cost of any walk, in the reals. -/
theorem passageTime_le_walkCost_real (ω : Config) {u v : ℤ × ℤ} (γ : grid.Walk u v) :
    (passageTime ω u v : ℝ) ≤ walkCost ω γ := by
  have h : passageTime ω u v ≤ walkCost ω γ := ciInf_le (OrderBot.bddBelow _) γ
  exact_mod_cast h

/-- A real number at most the cost of every walk from `u` to `v` is at most the passage time. -/
theorem le_passageTime_of_forall_walkCost (ω : Config) {u v : ℤ × ℤ} (K : ℝ)
    (h : ∀ γ : grid.Walk u v, K ≤ walkCost ω γ) : K ≤ passageTime ω u v := by
  have hconn : grid.Connected := by
    rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm]
    exact Planar.squareLattice_connected
  have : Nonempty (grid.Walk u v) := hconn.preconnected u v
  rcases le_or_gt K 0 with hK | hK
  · exact hK.trans (NNReal.coe_nonneg _)
  · have h1 : K.toNNReal ≤ passageTime ω u v :=
      le_ciInf fun γ => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK.le]
        exact h γ
    have h2 := NNReal.coe_le_coe.2 h1
    rwa [Real.coe_toNNReal _ hK.le] at h2

/-- The cost of a walk starting with an edge is the cost of the edge plus the cost of the rest. -/
theorem walkCost_cons_eq (ω : Config) {u v w : ℤ × ℤ} (h : grid.Adj u v) (p : grid.Walk v w) :
    walkCost ω (Walk.cons h p) = walkCost ω (Walk.cons h Walk.nil) + walkCost ω p := by
  simp [walkCost, Walk.darts_cons]

/-- The one-sided bound turned into a lower bound for the cost of a walk `α` in `H` from `w_m` to `w_k`. -/
theorem le_walkCost_of_oneSided {ω : Config} {a : ℕ+} {b : ℕ} {H : Set (ℤ × ℤ)} {lam C : ℝ}
    (hone : OneSided ω a b H lam C) {m k : ℤ} (hm : m < 0) (hk : 0 ≤ k)
    (α : grid.Walk (stairVertex a b m) (stairVertex a b k)) (hα : ∀ v ∈ α.support, v ∈ H) :
    (passageTime ω (stairVertex a b 0) (stairVertex a b k) : ℝ) +
        lam * passageTime ω (stairVertex a b m) (stairVertex a b 0) - C ≤ walkCost ω α := by
  have h3 := (hone m k hm hk).trans (passageTimeIn_le_walkCost ω α hα)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at h3
  exact h3

/-- The finishing step: a walk `α` in `H` from `w_m` to `w_k`, `k ≥ 0`, followed by a walk `γ` from `w_k` to `w_t`. -/
theorem finish_bound {ω : Config} {a : ℕ+} {b : ℕ} {H : Set (ℤ × ℤ)} {lam C : ℝ}
    (hone : OneSided ω a b H lam C) {m k t : ℤ} (hm : m < 0) (hk : 0 ≤ k)
    (α : grid.Walk (stairVertex a b m) (stairVertex a b k)) (hα : ∀ v ∈ α.support, v ∈ H)
    (γ : grid.Walk (stairVertex a b k) (stairVertex a b t)) :
    lam * passageTime ω (stairVertex a b m) (stairVertex a b 0) +
        passageTime ω (stairVertex a b 0) (stairVertex a b t) - C ≤ walkCost ω α + walkCost ω γ := by
  have h1 := le_walkCost_of_oneSided hone hm hk α hα
  have h2 := passageTime_triangle_real ω (stairVertex a b 0) (stairVertex a b k) (stairVertex a b t)
  have h3 := passageTime_le_walkCost_real ω γ
  linarith

/-- Every walk from a wall vertex of negative index `m` to the wall vertex `w_t`, `t ≥ 0`, preceded by a walk `α`
in a closed side `H` from `w_m`, costs at least `λ T(w_m, 0) + T(0, w_t) - C`. -/
theorem walk_bound (ω : Config) (a : ℕ+) (b : ℕ) {lam C : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hU : OneSided ω a b (stairUpper a b) lam C) (hL : OneSided ω a b (stairLower a b) lam C)
    {t : ℤ} (ht : 0 ≤ t) :
    ∀ {x y : ℤ × ℤ} (γ : grid.Walk x y), y = stairVertex a b t → ∀ m : ℤ, m < 0 →
      ∀ {H : Set (ℤ × ℤ)}, (H = stairUpper a b ∨ H = stairLower a b) →
      ∀ α : grid.Walk (stairVertex a b m) x, (∀ v ∈ α.support, v ∈ H) →
        lam * passageTime ω (stairVertex a b m) (stairVertex a b 0) +
            passageTime ω (stairVertex a b 0) (stairVertex a b t) - C ≤ walkCost ω α + walkCost ω γ := by
  have hone : ∀ {H : Set (ℤ × ℤ)}, (H = stairUpper a b ∨ H = stairLower a b) → OneSided ω a b H lam C := by
    intro H hH
    rcases hH with rfl | rfl
    exacts [hU, hL]
  intro x y γ
  induction γ with
  | nil =>
    intro hy m hm H hH α hα
    subst hy
    have := finish_bound (hone hH) hm ht α hα Walk.nil
    simpa using this
  | @cons x x' y h γ' ih =>
    intro hy m hm H hH α hα
    by_cases hP : ∃ k : ℤ, 0 ≤ k ∧ x = stairVertex a b k
    · obtain ⟨k, hk, rfl⟩ := hP
      subst hy
      exact finish_bound (hone hH) hm hk α hα (Walk.cons h γ')
    · by_cases hx' : x' ∈ H
      · have hα' : ∀ v ∈ (α.append (Walk.cons h Walk.nil)).support, v ∈ H := by
          intro v hv
          rw [Walk.support_append] at hv
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hα v hv
          · exact hx'
        have h1 := ih hy m hm hH _ hα'
        rw [walkCost_append_aux] at h1
        rw [walkCost_cons_eq ω h γ']
        push_cast at h1 ⊢
        linarith
      · have hxH : x ∈ H := hα x α.end_mem_support
        obtain ⟨k, rfl⟩ := exists_stairVertex_of_adj_of_mem_of_not_mem a b hH h hxH hx'
        have hk : k < 0 := by
          by_contra hk
          exact hP ⟨k, not_lt.1 hk, rfl⟩
        rcases mem_stairUpper_or_mem_stairLower a b x' with hx'U | hx'L
        · have h1 := ih hy k hk (Or.inl rfl) (Walk.cons h Walk.nil)
            (by
              intro v hv
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact stairVertex_mem_stairUpper a b k
              · exact hx'U)
          have h2 := passageTime_triangle_real ω (stairVertex a b m) (stairVertex a b k) (stairVertex a b 0)
          have h3 := passageTime_le_walkCost_real ω α
          have h4 : 0 ≤ (passageTime ω (stairVertex a b m) (stairVertex a b k) : ℝ) := NNReal.coe_nonneg _
          rw [walkCost_cons_eq ω h γ']
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h2 hlam0, mul_le_mul_of_nonneg_right hlam1 h4]
        · have h1 := ih hy k hk (Or.inr rfl) (Walk.cons h Walk.nil)
            (by
              intro v hv
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact stairVertex_mem_stairLower a b k
              · exact hx'L)
          have h2 := passageTime_triangle_real ω (stairVertex a b m) (stairVertex a b k) (stairVertex a b 0)
          have h3 := passageTime_le_walkCost_real ω α
          have h4 : 0 ≤ (passageTime ω (stairVertex a b m) (stairVertex a b k) : ℝ) := NNReal.coe_nonneg _
          rw [walkCost_cons_eq ω h γ']
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h2 hlam0, mul_le_mul_of_nonneg_right hlam1 h4]

/-- **The wall estimate from the one-sided bounds.** If for every `λ < 1` both closed sides of the staircase satisfy the
one-sided bound with some constant, then (W) holds for every `λ < 1` with the larger constant of the two sides. -/
theorem wall_estimate (ω : Config) (a : ℕ+) (b : ℕ)
    (hU : ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, OneSided ω a b (stairUpper a b) lam C)
    (hL : ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, OneSided ω a b (stairLower a b) lam C) :
    ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      (passageTime ω (stairVertex a b s) (stairVertex a b t) : ℝ) -
          passageTime ω (stairVertex a b 0) (stairVertex a b t) ≤
        passageTime ω (stairVertex a b s) (stairVertex a b 0) ∧
      lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C ≤
        (passageTime ω (stairVertex a b s) (stairVertex a b t) : ℝ) -
          passageTime ω (stairVertex a b 0) (stairVertex a b t) := by
  intro lam hlam
  obtain ⟨CU, hCU⟩ := hU (max lam 0) (max_lt hlam one_pos)
  obtain ⟨CL, hCL⟩ := hL (max lam 0) (max_lt hlam one_pos)
  refine ⟨max CU CL, fun s t hs ht => ⟨?_, ?_⟩⟩
  · have := passageTime_triangle_real ω (stairVertex a b s) (stairVertex a b 0) (stairVertex a b t)
    linarith
  · have hwalk := le_passageTime_of_forall_walkCost ω
      (max lam 0 * passageTime ω (stairVertex a b s) (stairVertex a b 0) +
        passageTime ω (stairVertex a b 0) (stairVertex a b t) - max CU CL)
      (u := stairVertex a b s) (v := stairVertex a b t) fun γ => by
        have h := walk_bound ω a b (le_max_right lam 0) (max_le hlam.le zero_le_one)
          (hCU.mono (le_max_left _ _)) (hCL.mono (le_max_right _ _)) ht γ rfl s hs (Or.inl rfl)
          Walk.nil (by
            intro v hv
            simp only [Walk.support_nil, List.mem_singleton] at hv
            subst hv
            exact stairVertex_mem_stairUpper a b s)
        simpa [walkCost] using h
    have h1 : lam * (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) ≤
        max lam 0 * passageTime ω (stairVertex a b s) (stairVertex a b 0) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (NNReal.coe_nonneg _)
    linarith

end AhlbergHoffman.Ordinary.StairWallExcessAux
