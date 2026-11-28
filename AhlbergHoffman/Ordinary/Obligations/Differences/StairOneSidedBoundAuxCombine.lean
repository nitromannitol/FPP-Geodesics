/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchange
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinear
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairOneSidedBoundAuxShape

/-!
# Helper lemmas for the one-sided bound: the deterministic deduction

Source: Part I, Section 7 (`D(a, h) ≥ T(0, h) + λ T(a, 0) - C_λ` for `a < 0 ≤ h`).

For `w_{-kN} ≤ w_s < w_0 ≤ w_t` the exchange inequality (7.1) at `w_{-kN}, w_s, 0, w_t` turns the sublinear excess
bound (7.2) at `w_{-kN}` into the same bound at `w_s`: `D(0, t) + D(s, 0) ≤ D(s, t) + ε k`. The linear growth
`T(w_s, 0) ≥ c |s| - K` of the passage time to the staircase absorbs `ε k` into `(1 - λ) T(w_s, 0)` for the choice
`ε = (1 - λ) c N`, up to a constant. The finitely many starts with `k < k₀` use the triangle inequality.
-/

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairOneSidedBoundAux

variable (a : ℕ+) (b : ℕ)

theorem stairVertex_zero : stairVertex a b 0 = 0 := by
  have h := stairVertex_period a b 0
  simp only [zero_mul] at h
  rw [h]
  rfl

/-- A walk along the staircase, all of whose vertices are staircase vertices. -/
theorem exists_walk_stair (i : ℤ) (n : ℕ) :
    ∃ p : grid.Walk (stairVertex a b i) (stairVertex a b (i + n)),
      ∀ v ∈ p.support, v ∈ Set.range (stairVertex a b) := by
  induction n with
  | zero =>
    refine ⟨(SimpleGraph.Walk.nil).copy rfl (by simp), ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_copy] at hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨i, hv.symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨(p.concat (stairVertex_adj a b (i + n))).copy rfl (by push_cast; rw [add_assoc]), ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hp v hv
    · simp only [List.mem_singleton] at hv
      exact ⟨_, hv.symm⟩

/-- The internal passage time between two staircase vertices of a side is finite. -/
theorem passageTimeIn_stair_ne_top (ω : Config) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) {i l : ℤ} (hil : i ≤ l) :
    passageTimeIn ω H (stairVertex a b i) (stairVertex a b l) ≠ ⊤ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = i + n := ⟨(l - i).toNat, by omega⟩
  obtain ⟨p, hp⟩ := exists_walk_stair a b i n
  have hsub : ∀ v ∈ p.support, v ∈ H := by
    intro v hv
    obtain ⟨k, rfl⟩ := hp v hv
    rcases hH with rfl | rfl
    · exact stairVertex_mem_stairUpper a b k
    · exact stairVertex_mem_stairLower a b k
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (passageTimeIn_le_walkCost ω p hsub)

/-- The exchange inequality transports an excess bound from `w_n` to any later `w_s`, `n ≤ s ≤ 0`. -/
theorem excess_step (ω : Config) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) {n s t : ℤ} (hn : n ≤ s) (hs : s ≤ 0) (ht : 0 ≤ t) {δ : ℝ≥0∞}
    (hex : passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
        passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t) ≤
      passageTimeIn ω H (stairVertex a b n) (stairVertex a b t) + δ) :
    passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t) +
        passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0) ≤
      passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) + δ := by
  have hexch := passageTimeIn_stair_exchange ω a b hb hH hn hs ht
  have hfin := passageTimeIn_stair_ne_top a b ω hH (hn.trans hs)
  have key : passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
        (passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t) +
          passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0)) ≤
      passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
        (passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) + δ) := by
    calc _ = (passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
            passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t)) +
          passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0) := by rw [add_assoc]
      _ ≤ (passageTimeIn ω H (stairVertex a b n) (stairVertex a b t) + δ) +
          passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0) := by gcongr
      _ = (passageTimeIn ω H (stairVertex a b n) (stairVertex a b t) +
          passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0)) + δ := by ring
      _ ≤ (passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
          passageTimeIn ω H (stairVertex a b s) (stairVertex a b t)) + δ := by gcongr
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_left hfin).1 key

/-- A real-valued form of `excess_step`: the lower bound `T(0, t) + T(s, 0) - x ≤ D(s, t)`. -/
theorem ofReal_le_of_excess (ω : Config) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) {n s t : ℤ} (hn : n ≤ s) (hs : s ≤ 0) (ht : 0 ≤ t) {x : ℝ}
    (hx : 0 ≤ x)
    (hex : passageTimeIn ω H (stairVertex a b n) (stairVertex a b 0) +
        passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t) ≤
      passageTimeIn ω H (stairVertex a b n) (stairVertex a b t) + ENNReal.ofReal x) :
    ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) +
        passageTime ω (stairVertex a b s) (stairVertex a b 0) - x) ≤
      passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) := by
  have h1 := excess_step a b ω hb hH hn hs ht hex
  have hT1 := passageTime_le_passageTimeIn ω H (stairVertex a b 0) (stairVertex a b t)
  have hT2 := passageTime_le_passageTimeIn ω H (stairVertex a b s) (stairVertex a b 0)
  set L : ℝ := (passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) with hL
  set X : ℝ := (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) with hX
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hX0 : 0 ≤ X := NNReal.coe_nonneg _
  have h2 : ENNReal.ofReal (L + X) ≤
      passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) + ENNReal.ofReal x := by
    rw [ENNReal.ofReal_add hL0 hX0, hL, hX, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    exact (add_le_add hT1 hT2).trans h1
  by_cases hneg : L + X - x ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hneg]
    exact zero_le
  · replace hneg := not_le.1 hneg
    have : ENNReal.ofReal (L + X) = ENNReal.ofReal (L + X - x) + ENNReal.ofReal x := by
      rw [← ENNReal.ofReal_add hneg.le hx]
      congr 1
      ring
    rw [this] at h2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-- The triangle inequality bound `T(0, t) - T(s, 0) ≤ D(s, t)`. -/
theorem ofReal_le_of_triangle (ω : Config) (H : Set (ℤ × ℤ)) (s t : ℤ) :
    ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) -
        passageTime ω (stairVertex a b s) (stairVertex a b 0)) ≤
      passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) := by
  have h1 := Shape.passageTime_triangle ω (stairVertex a b 0) (stairVertex a b s) (stairVertex a b t)
  have h2 := Shape.passageTime_symm ω (stairVertex a b 0) (stairVertex a b s)
  have h3 := passageTime_le_passageTimeIn ω H (stairVertex a b s) (stairVertex a b t)
  refine le_trans ?_ h3
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h2] at h1
  have : ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ≥0) : ℝ) ≤
      (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) +
        (passageTime ω (stairVertex a b s) (stairVertex a b t) : ℝ) := by exact_mod_cast h1
  linarith

/-- **The one-sided bound for `0 < λ < 1`, deterministically.** If the excess bound (7.2) holds for `ω` and `ω`
satisfies the rooted shape theorem for `μ`, then `D(w_s, w_t) ≥ T(0, w_t) + λ T(w_s, 0) - C` for `s < 0 ≤ t`. -/
theorem exists_const_of_pos (μ : PlaneNorm) (ω : Config) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b)
    (hex : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ h : ℤ, 0 ≤ h →
      passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b 0) +
          passageTimeIn ω H (stairVertex a b 0) (stairVertex a b h) ≤
        passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b h) +
          ENNReal.ofReal (ε * k))
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1) :
    ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) +
          lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C) ≤
        passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) := by
  have ha := a.pos
  have hN : (0 : ℤ) < 4 * a + 4 * b := by omega
  have hNr : (0 : ℝ) < ((4 * a + 4 * b : ℤ) : ℝ) := by exact_mod_cast hN
  obtain ⟨c, hc, K₁, hK₁⟩ := exists_stair_lower_bound a b μ ω hshape
  set K₀ := max K₁ 0 with hK₀def
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  have hK₀ : ∀ s : ℤ, c * |(s : ℝ)| - K₀ ≤
      (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) := by
    intro s
    rw [Shape.passageTime_symm ω (stairVertex a b s) (stairVertex a b 0), stairVertex_zero]
    have h1 := hK₁ s
    have h2 := le_max_left K₁ 0
    linarith
  have hlam1 : 0 < 1 - lam := by linarith
  set ε : ℝ := (1 - lam) * c * ((4 * a + 4 * b : ℤ) : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hex ε hε0)
  obtain ⟨M₂, hM₂⟩ := ((Set.finite_Icc (-(K : ℤ) * (4 * a + 4 * b)) (-1)).image
    fun s : ℤ => (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ)).bddAbove
  have hM₂' : ∀ s : ℤ, -(K : ℤ) * (4 * a + 4 * b) ≤ s → s ≤ -1 →
      (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) ≤ max M₂ 0 :=
    fun s h1 h2 => (hM₂ ⟨s, ⟨h1, h2⟩, rfl⟩).trans (le_max_left _ _)
  have hM₃ : 0 ≤ (1 + lam) * max M₂ 0 := by positivity
  refine ⟨(1 - lam) * K₀ + ε + (1 + lam) * max M₂ 0, fun s t hs ht => ?_⟩
  obtain ⟨j, r, h0, h1, hsj⟩ := exists_stairIndex_decomp a b s
  have hj : j ≤ -1 := by
    by_contra hcon
    have : 0 ≤ j * (4 * (a : ℤ) + 4 * b) := mul_nonneg (by omega) hN.le
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -j := ⟨(-j).toNat, by omega⟩
  have hn : -(k : ℤ) * (4 * a + 4 * b) = j * (4 * a + 4 * b) := by rw [hk]; ring
  have hns : -(k : ℤ) * (4 * a + 4 * b) ≤ s := by linarith
  have hs0 : s ≤ 0 := hs.le
  have hX := hK₀ s
  have hX0 : 0 ≤ (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) := NNReal.coe_nonneg _
  by_cases hkK : K ≤ k
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_le_of_excess a b ω hb hH hns hs0 ht (x := ε * k) (by positivity) (hK k hkK t ht))
    have hkr : ((4 * a + 4 * b : ℤ) : ℝ) * ((k : ℝ) - 1) < |(s : ℝ)| := by
      have hz : ((k : ℤ) - 1) * (4 * a + 4 * b) < -s := by linarith
      have hz' : (((k : ℤ) - 1) * (4 * a + 4 * b) : ℤ) < ((-s : ℤ) : ℝ) := by exact_mod_cast hz
      rw [abs_of_neg (by exact_mod_cast hs)]
      push_cast at hz' ⊢
      linarith
    have e1 : (1 - lam) * c * (((4 * a + 4 * b : ℤ) : ℝ) * ((k : ℝ) - 1)) ≤ (1 - lam) * c * |(s : ℝ)| :=
      mul_le_mul_of_nonneg_left hkr.le (by positivity)
    have e2 : (1 - lam) * (c * |(s : ℝ)|) ≤
        (1 - lam) * (↑(passageTime ω (stairVertex a b s) (stairVertex a b 0)) + K₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam1.le
    have e3 : ε * (k : ℝ) = (1 - lam) * c * (((4 * a + 4 * b : ℤ) : ℝ) * ((k : ℝ) - 1)) + ε := by
      rw [hε]; ring
    nlinarith
  · push Not at hkK
    have hX1 : -(K : ℤ) * (4 * a + 4 * b) ≤ s := by
      have := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hkK.le : (k : ℤ) ≤ K) hN.le
      linarith
    have hXle := hM₂' s hX1 (by omega)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_le_of_triangle a b ω H s t)
    have : (1 + lam) * (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) ≤
        (1 + lam) * max M₂ 0 := mul_le_mul_of_nonneg_left hXle (by linarith)
    nlinarith

/-- **The one-sided bound, deterministically.** Under the same hypotheses, for every `λ < 1` there is a constant. -/
theorem exists_const (μ : PlaneNorm) (ω : Config) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b)
    (hex : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ h : ℤ, 0 ≤ h →
      passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b 0) +
          passageTimeIn ω H (stairVertex a b 0) (stairVertex a b h) ≤
        passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b h) +
          ENNReal.ofReal (ε * k))
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    {lam : ℝ} (hlam : lam < 1) :
    ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) +
          lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C) ≤
        passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) := by
  obtain ⟨C, hC⟩ := exists_const_of_pos a b μ ω hb hH hex hshape (lam := max lam (1 / 2))
    (lt_max_of_lt_right (by norm_num)) (max_lt hlam (by norm_num))
  refine ⟨C, fun s t hs ht => (ENNReal.ofReal_le_ofReal ?_).trans (hC s t hs ht)⟩
  have h1 := le_max_left lam (1 / 2)
  have h2 : 0 ≤ (passageTime ω (stairVertex a b s) (stairVertex a b 0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end AhlbergHoffman.Ordinary.StairOneSidedBoundAux
