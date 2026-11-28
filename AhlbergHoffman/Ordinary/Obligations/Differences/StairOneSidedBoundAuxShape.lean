/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Ordinary.Core.Staircase

/-!
# Helper lemmas for the one-sided bound: the shape theorem along the staircase

Source: Part I, Section 7 ("`T(a, 0) / k → μ(Q) > 0`").

The staircase is quasi-periodic: `w_{jN + r} = w_r + jQ` for `0 ≤ r < N`, where `N = 4a + 4b` and `Q = (4a, 4b)`. A
norm `μ` is positive on `Q ≠ 0`, so `μ(w_s)` and `‖w_s‖` are comparable with `|s|`, and the rooted shape theorem
`T(0, z) = μ(z) + o(‖z‖)` gives a linear lower bound `T(0, w_s) ≥ c |s| - K` for the passage time to the staircase
vertices.
-/

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairOneSidedBoundAux

variable (a : ℕ+) (b : ℕ)

theorem toPlane_apply_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by
  simp [toPlane]

theorem toPlane_apply_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by
  simp [toPlane]

/-- A lattice point is nonzero in the plane unless it is zero. -/
theorem toPlane_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [toPlane_apply_zero, toPlane_apply_one] at h0 h1
  have h0' : z.1 = 0 := by simpa using h0
  have h1' : z.2 = 0 := by simpa using h1
  ext <;> simp [h0', h1']

/-- Translating by `j` periods adds `j Q` in the plane. -/
theorem toPlane_add_period (u v : ℤ × ℤ) (j : ℤ) (h1 : u.1 = v.1 + j * (4 * a))
    (h2 : u.2 = v.2 + j * (4 * b)) :
    toPlane u = toPlane v + (j : ℝ) • toPlane ((4 * a : ℤ), (4 * b : ℤ)) := by
  ext i
  fin_cases i
  · simp [toPlane_apply_zero, h1]
  · simp [toPlane_apply_one, h2]

/-- The vertex of index `k` of the staircase has coordinate sum `k`. -/
theorem stair_coord_sum (k : ℤ) : (stairVertex a b k).1 + (stairVertex a b k).2 = k := by
  have ha := a.pos
  obtain ⟨j, r, h0, h1, rfl⟩ := exists_stairIndex_decomp a b k
  have e : j * (4 * (a : ℤ) + 4 * b) = j * (4 * a) + j * (4 * b) := by ring
  rw [stairVertex_mul_add a b j r h0 h1]
  split_ifs <;> dsimp only <;> omega

/-- Only finitely many staircase indices land in a finite set of sites. -/
theorem finite_stair_preimage {F : Set (ℤ × ℤ)} (hF : F.Finite) : {s : ℤ | stairVertex a b s ∈ F}.Finite := by
  refine (hF.image fun z : ℤ × ℤ => z.1 + z.2).subset fun s hs => ⟨stairVertex a b s, hs, ?_⟩
  exact stair_coord_sum a b s

/-- Quasi-periodicity of the staircase: `w_{jN + r} = w_r + j Q`, coordinatewise. -/
theorem stairVertex_shift (j r : ℤ) (h0 : 0 ≤ r) (h1 : r < 4 * a + 4 * b) :
    (stairVertex a b (j * (4 * a + 4 * b) + r)).1 = (stairVertex a b r).1 + j * (4 * a) ∧
      (stairVertex a b (j * (4 * a + 4 * b) + r)).2 = (stairVertex a b r).2 + j * (4 * b) := by
  have ha := a.pos
  have h := stairVertex_mul_add a b 0 r h0 h1
  rw [zero_mul, zero_add] at h
  rw [stairVertex_mul_add a b j r h0 h1, h]
  split_ifs <;> dsimp only <;> constructor <;> ring

/-- The period vector `Q = (4a, 4b)` of the staircase, as a point of the plane. -/
noncomputable def periodPlane : Plane := toPlane ((4 * a : ℤ), (4 * b : ℤ))

theorem periodPlane_ne_zero : periodPlane a b ≠ 0 := by
  refine toPlane_ne_zero (z := ((4 * a : ℤ), (4 * b : ℤ))) fun h => ?_
  have := congrArg Prod.fst h
  simp at this

/-- A norm is positive on the period vector. -/
theorem norm_period_pos (μ : PlaneNorm) : 0 < μ.1 (periodPlane a b) :=
  lt_of_le_of_ne (apply_nonneg _ _) fun h => periodPlane_ne_zero a b (μ.2 _ h.symm)

/-- The values of a seminorm and of the Euclidean norm on the finitely many offsets `w_r`, `0 ≤ r < N`, are bounded. -/
theorem exists_bound_offsets (μ : Seminorm ℝ Plane) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℤ, 0 ≤ r → r < 4 * a + 4 * b →
      μ (toPlane (stairVertex a b r)) ≤ M ∧ ‖toPlane (stairVertex a b r)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((Set.finite_Ico (0 : ℤ) (4 * a + 4 * b)).image
    fun r => max (μ (toPlane (stairVertex a b r))) ‖toPlane (stairVertex a b r)‖).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun r h0 h1 => ?_⟩
  have h := hM ⟨r, ⟨h0, h1⟩, rfl⟩
  exact ⟨((le_max_left _ _).trans h).trans (le_max_left _ _), ((le_max_right _ _).trans h).trans (le_max_left _ _)⟩

/-- A passage time to a vertex off the finite bad set: the pointwise linear lower bound. -/
theorem lower_bound_of_good (μ : PlaneNorm) (ω : Config) {M ε : ℝ} (hε : 0 < ε)
    (hM : ∀ r : ℤ, 0 ≤ r → r < 4 * a + 4 * b →
      μ.1 (toPlane (stairVertex a b r)) ≤ M ∧ ‖toPlane (stairVertex a b r)‖ ≤ M)
    (hεQ : ε * ‖periodPlane a b‖ ≤ μ.1 (periodPlane a b) / 2) (s : ℤ)
    (hne : stairVertex a b s ≠ 0)
    (hg : |(passageTime ω 0 (stairVertex a b s) : ℝ) - μ.1 (toPlane (stairVertex a b s))| /
      ‖toPlane (stairVertex a b s)‖ < ε) :
    μ.1 (periodPlane a b) / (2 * (4 * a + 4 * b : ℤ)) * |(s : ℝ)| -
        (μ.1 (periodPlane a b) / 2 + M * (1 + ε)) ≤ (passageTime ω 0 (stairVertex a b s) : ℝ) := by
  have ha := a.pos
  have hN : (0 : ℤ) < 4 * a + 4 * b := by omega
  have hNr : (0 : ℝ) < ((4 * a + 4 * b : ℤ) : ℝ) := by exact_mod_cast hN
  set m := μ.1 (periodPlane a b) with hm
  have hm0 : 0 < m := norm_period_pos a b μ
  obtain ⟨j, r, h0, h1, rfl⟩ := exists_stairIndex_decomp a b s
  obtain ⟨hMr, hMr'⟩ := hM r h0 h1
  obtain ⟨e1, e2⟩ := stairVertex_shift a b j r h0 h1
  have hdecomp := toPlane_add_period a b _ _ j e1 e2
  have hnorm_pos : 0 < ‖toPlane (stairVertex a b (j * (4 * a + 4 * b) + r))‖ :=
    norm_pos_iff.2 (toPlane_ne_zero hne)
  set z := stairVertex a b (j * (4 * a + 4 * b) + r) with hz
  have hT := (div_lt_iff₀ hnorm_pos).1 hg
  have hT' := (abs_lt.1 hT).1
  -- lower bound of `μ(z)`
  have hμz : |(j : ℝ)| * m - M ≤ μ.1 (toPlane z) := by
    have h1 : μ.1 ((j : ℝ) • periodPlane a b) ≤ μ.1 (toPlane z) + μ.1 (toPlane (stairVertex a b r)) := by
      have : (j : ℝ) • periodPlane a b = toPlane z - toPlane (stairVertex a b r) := by
        rw [hdecomp]; simp [periodPlane]
      rw [this]
      calc μ.1 (toPlane z - toPlane (stairVertex a b r)) ≤ μ.1 (toPlane z) + μ.1 (-toPlane (stairVertex a b r)) :=
            by simpa [sub_eq_add_neg] using map_add_le_add μ.1 (toPlane z) (-toPlane (stairVertex a b r))
        _ = _ := by rw [map_neg_eq_map]
    have h2 : μ.1 ((j : ℝ) • periodPlane a b) = |(j : ℝ)| * m := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    linarith
  -- upper bound of `‖z‖`
  have hnz : ‖toPlane z‖ ≤ |(j : ℝ)| * ‖periodPlane a b‖ + M := by
    have : toPlane z = toPlane (stairVertex a b r) + (j : ℝ) • periodPlane a b := hdecomp
    rw [this]
    calc ‖toPlane (stairVertex a b r) + (j : ℝ) • periodPlane a b‖
        ≤ ‖toPlane (stairVertex a b r)‖ + ‖(j : ℝ) • periodPlane a b‖ := norm_add_le _ _
      _ ≤ M + |(j : ℝ)| * ‖periodPlane a b‖ := by
          rw [norm_smul, Real.norm_eq_abs]; linarith
      _ = _ := by ring
  -- the comparison of `|s|` and `|j|`
  have hs : |((j * (4 * a + 4 * b) + r : ℤ) : ℝ)| ≤ (|(j : ℝ)| + 1) * ((4 * a + 4 * b : ℤ) : ℝ) := by
    have : |j * (4 * a + 4 * b) + r| ≤ (|j| + 1) * (4 * a + 4 * b) := by
      rw [abs_le]
      constructor <;> rcases abs_cases j with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    exact_mod_cast this
  -- combine
  have hεj : ε * (|(j : ℝ)| * ‖periodPlane a b‖) ≤ |(j : ℝ)| * (m / 2) := by
    have := mul_le_mul_of_nonneg_left hεQ (abs_nonneg (j : ℝ))
    linarith
  have hεM : ε * ‖toPlane z‖ ≤ ε * (|(j : ℝ)| * ‖periodPlane a b‖) + ε * M :=
    by nlinarith
  have hjs : |(j : ℝ)| * m / 2 - M * (1 + ε) ≤ (passageTime ω 0 z : ℝ) := by
    nlinarith
  have hcs : ((m / (2 * (4 * a + 4 * b : ℤ))) * |((j * (4 * a + 4 * b) + r : ℤ) : ℝ)|) ≤
      (|(j : ℝ)| + 1) * m / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hs hm0.le
    nlinarith
  linarith

/-- **Linear growth of the passage time to the staircase.** On a configuration satisfying the rooted shape
theorem for the norm `μ`, `T(0, w_s) ≥ c |s| - K` for all indices `s`, with `c > 0`. -/
theorem exists_stair_lower_bound (μ : PlaneNorm) (ω : Config)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ s : ℤ,
      c * |(s : ℝ)| - K ≤ (passageTime ω 0 (stairVertex a b s) : ℝ) := by
  have ha := a.pos
  have hN : (0 : ℤ) < 4 * a + 4 * b := by omega
  have hNr : (0 : ℝ) < ((4 * a + 4 * b : ℤ) : ℝ) := by exact_mod_cast hN
  set m := μ.1 (periodPlane a b) with hm
  have hm0 : 0 < m := norm_period_pos a b μ
  have hnQ : 0 < ‖periodPlane a b‖ := norm_pos_iff.2 (periodPlane_ne_zero a b)
  obtain ⟨M, hM0, hM⟩ := exists_bound_offsets a b μ.1
  set ε := m / (2 * ‖periodPlane a b‖) with hε
  have hε0 : 0 < ε := by positivity
  have hεQ : ε * ‖periodPlane a b‖ ≤ m / 2 := by
    rw [hε]; field_simp; exact le_rfl
  have hev := hshape.eventually (gt_mem_nhds hε0)
  rw [Filter.eventually_cofinite] at hev
  have hbad := (finite_stair_preimage a b hev).union (Set.finite_singleton (0 : ℤ))
  obtain ⟨B, hB⟩ := (hbad.image fun s : ℤ => |(s : ℝ)|).bddAbove
  have hc : 0 < m / (2 * ((4 * a + 4 * b : ℤ) : ℝ)) := by positivity
  refine ⟨m / (2 * ((4 * a + 4 * b : ℤ) : ℝ)), hc, max (m / 2 + M * (1 + ε)) (m / (2 * ((4 * a + 4 * b : ℤ) : ℝ)) * B),
    fun s => ?_⟩
  by_cases hs : s ∈ {s : ℤ | stairVertex a b s ∈ {z : ℤ × ℤ | ¬ (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) z < ε}} ∪ {0}
  · have h1 : |(s : ℝ)| ≤ B := hB ⟨s, hs, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : 0 ≤ (passageTime ω 0 (stairVertex a b s) : ℝ) := NNReal.coe_nonneg _
    have h4 := le_max_right (m / 2 + M * (1 + ε)) (m / (2 * ((4 * a + 4 * b : ℤ) : ℝ)) * B)
    linarith
  · have hs0 : s ≠ 0 := fun h => hs (Or.inr h)
    have hsF : ¬ stairVertex a b s ∈ {z : ℤ × ℤ | ¬ (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) z < ε} := fun h => hs (Or.inl h)
    have hg := not_not.1 hsF
    have hne : stairVertex a b s ≠ 0 := fun h => hs0 (by
      have := stair_coord_sum a b s
      rw [h] at this
      simpa using this.symm)
    have h1 := lower_bound_of_good a b μ ω hε0 hM hεQ s hne hg
    have h4 := le_max_left (m / 2 + M * (1 + ε)) (m / (2 * ((4 * a + 4 * b : ℤ) : ℝ)) * B)
    linarith

end AhlbergHoffman.Ordinary.StairOneSidedBoundAux
