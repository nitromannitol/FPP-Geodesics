/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Helper lemmas: two lattice directions bracketing a unit vector

Source: Part I, Section 7 (two rational directions strictly on either side of `u`
within a short arc).

For a unit vector `u` with perpendicular `u^⊥ = (-u₁, u₀)` and large `n`, the lattice points nearest to
`n u - 2 u^⊥` and `n u + 2 u^⊥` lie strictly on the two sides of the line through `u` (their cross products with `u`
have opposite signs), at distance at most `5` from `n u`, hence in directions within `10 / n` of `u`.
The unit vector `u` is then a positive combination of the two directions, which are at an acute angle.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.OriginExcessAux

open AhlbergHoffman

/-- Real algebra of the bracket: if `(x₀, y₀)` and `(x₁, y₁)` lie on the two sides of the direction `(u₀, u₁)` at an
angle below `45°`, then `u` is a positive combination of them and their scalar product is positive. -/
theorem real_bracket (u0 u1 x₀ y₀ x₁ y₁ : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1)
    (hc0 : u0 * y₀ - u1 * x₀ < 0) (hc1 : 0 < u0 * y₁ - u1 * x₁)
    (hd0 : -(u0 * x₀ + u1 * y₀) < u0 * y₀ - u1 * x₀) (hd1 : u0 * y₁ - u1 * x₁ < u0 * x₁ + u1 * y₁) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ u0 = α * x₀ + β * x₁ ∧ u1 = α * y₀ + β * y₁ ∧ 0 < x₀ * x₁ + y₀ * y₁ := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, s = u0 * x₀ + u1 * y₀ := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = u0 * y₀ - u1 * x₀ := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = u0 * x₁ + u1 * y₁ := ⟨_, rfl⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, t = u0 * y₁ - u1 * x₁ := ⟨_, rfl⟩
  have hx₀ : x₀ = s₀ * u0 - t₀ * u1 := by rw [hs₀, ht₀]; linear_combination (-x₀) * hu
  have hy₀ : y₀ = s₀ * u1 + t₀ * u0 := by rw [hs₀, ht₀]; linear_combination (-y₀) * hu
  have hx₁ : x₁ = s₁ * u0 - t₁ * u1 := by rw [hs₁, ht₁]; linear_combination (-x₁) * hu
  have hy₁ : y₁ = s₁ * u1 + t₁ * u0 := by rw [hs₁, ht₁]; linear_combination (-y₁) * hu
  rw [← hs₀, ← ht₀] at hd0
  rw [← ht₀] at hc0
  rw [← hs₁, ← ht₁] at hd1
  rw [← ht₁] at hc1
  have hs0pos : 0 < s₀ := by linarith
  have hs1pos : 0 < s₁ := by linarith
  have hΔ : 0 < s₀ * t₁ - s₁ * t₀ := by nlinarith
  refine ⟨t₁ / (s₀ * t₁ - s₁ * t₀), -t₀ / (s₀ * t₁ - s₁ * t₀), div_pos hc1 hΔ, div_pos (by linarith) hΔ, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ.ne', hx₀, hx₁]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ.ne', hy₀, hy₁]
    ring
  · have h : x₀ * x₁ + y₀ * y₁ = (s₀ * s₁ + t₀ * t₁) * (u0 ^ 2 + u1 ^ 2) := by
      rw [hx₀, hx₁, hy₀, hy₁]; ring
    rw [h, hu, mul_one]
    nlinarith

/-- The bracket for lattice points: if `q₀`, `q₁` lie on the two sides of `u` at an angle below `45°`, then their
directions are distinct, at an acute angle, and `u` is a positive combination of them. -/
theorem bracket_of_cross (u : Plane) (hu : ‖u‖ = 1) (q₀ q₁ : ℤ × ℤ)
    (hc0 : u 0 * (q₀.2 : ℝ) - u 1 * q₀.1 < 0) (hc1 : 0 < u 0 * (q₁.2 : ℝ) - u 1 * q₁.1)
    (hd0 : -(u 0 * q₀.1 + u 1 * q₀.2) < u 0 * (q₀.2 : ℝ) - u 1 * q₀.1)
    (hd1 : u 0 * (q₁.2 : ℝ) - u 1 * q₁.1 < u 0 * q₁.1 + u 1 * q₁.2) :
    unitDir q₀ ≠ unitDir q₁ ∧ 0 < inner ℝ (unitDir q₀) (unitDir q₁) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • unitDir q₀ + c₂ • unitDir q₁ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← Convex.norm_sq_eq, hu]; norm_num
  have hq₀ : q₀ ≠ 0 := by rintro rfl; simp at hc0
  have hq₁ : q₁ ≠ 0 := by rintro rfl; simp at hc1
  have hn₀ : 0 < ‖toPlane q₀‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hq₀)
  have hn₁ : 0 < ‖toPlane q₁‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hq₁)
  obtain ⟨α, β, hα, hβ, h0, h1, hin⟩ := real_bracket (u 0) (u 1) q₀.1 q₀.2 q₁.1 q₁.2 hu2 hc0 hc1 hd0 hd1
  have c0 : ∀ q : ℤ × ℤ, unitDir q 0 = ‖toPlane q‖⁻¹ * q.1 := fun q => by
    simp [unitDir, Shape.toPlane_apply_zero]
  have c1 : ∀ q : ℤ × ℤ, unitDir q 1 = ‖toPlane q‖⁻¹ * q.2 := fun q => by
    simp [unitDir, Shape.toPlane_apply_one]
  refine ⟨?_, ?_, α * ‖toPlane q₀‖, β * ‖toPlane q₁‖, by positivity, by positivity, ?_⟩
  · intro h
    have h' := congrArg (fun v : Plane => u 0 * v 1 - u 1 * v 0) h
    simp only [c0, c1] at h'
    have e0 : u 0 * (‖toPlane q₀‖⁻¹ * q₀.2) - u 1 * (‖toPlane q₀‖⁻¹ * q₀.1) =
        ‖toPlane q₀‖⁻¹ * (u 0 * q₀.2 - u 1 * q₀.1) := by ring
    have e1 : u 0 * (‖toPlane q₁‖⁻¹ * q₁.2) - u 1 * (‖toPlane q₁‖⁻¹ * q₁.1) =
        ‖toPlane q₁‖⁻¹ * (u 0 * q₁.2 - u 1 * q₁.1) := by ring
    rw [e0, e1] at h'
    have := mul_neg_of_pos_of_neg (inv_pos.2 hn₀) hc0
    have := mul_pos (inv_pos.2 hn₁) hc1
    linarith
  · rw [Convex.inner_eq, c0, c0, c1, c1]
    have : ‖toPlane q₀‖⁻¹ * q₀.1 * (‖toPlane q₁‖⁻¹ * q₁.1) + ‖toPlane q₀‖⁻¹ * q₀.2 * (‖toPlane q₁‖⁻¹ * q₁.2) =
        ‖toPlane q₀‖⁻¹ * ‖toPlane q₁‖⁻¹ * (q₀.1 * q₁.1 + q₀.2 * q₁.2) := by ring
    rw [this]
    exact mul_pos (mul_pos (inv_pos.2 hn₀) (inv_pos.2 hn₁)) hin
  · rw [Convex.eq_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c0, c1]
    constructor
    · rw [h0]; field_simp
    · rw [h1]; field_simp

/-- `|a e| ≤ 1/2` for `|a| ≤ 1`, `|e| ≤ 1/2`. -/
theorem abs_mul_le_half {a e : ℝ} (ha : |a| ≤ 1) (he : |e| ≤ 1 / 2) : |a * e| ≤ 1 / 2 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg e]

/-- One rounded point `(X, Y) = n u + 2 ε u^⊥ + (a, b)` (`ε = ±1`, `|a|, |b| ≤ 1/2`, `u^⊥ = (-u₁, u₀)`): the cross
product with `u` is `2 ε` up to `1`, the scalar product with `u` is `n` up to `1`, and the coordinates differ from
those of `n u` by at most `5/2`. -/
theorem round_point_aux (u0 u1 n ε a b X Y : ℝ) (hu2 : u0 ^ 2 + u1 ^ 2 = 1) (hu0 : |u0| ≤ 1) (hu1 : |u1| ≤ 1)
    (hε : |ε| = 1) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hX : X = n * u0 - 2 * ε * u1 + a)
    (hY : Y = n * u1 + 2 * ε * u0 + b) :
    |u0 * Y - u1 * X - 2 * ε| ≤ 1 ∧ |u0 * X + u1 * Y - n| ≤ 1 ∧ |X - n * u0| ≤ 5 / 2 ∧ |Y - n * u1| ≤ 5 / 2 := by
  have m1 := abs_mul_le_half hu0 hb
  have m2 := abs_mul_le_half hu1 ha
  have m3 := abs_mul_le_half hu0 ha
  have m4 := abs_mul_le_half hu1 hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u0 * Y - u1 * X - 2 * ε = u0 * b - u1 * a := by
      rw [hX, hY]; linear_combination (2 * ε) * hu2
    rw [e]
    exact (abs_sub _ _).trans (by linarith [m1, m2, abs_neg (u1 * a), abs_mul u1 a, abs_mul u0 b])
  · have e : u0 * X + u1 * Y - n = u0 * a + u1 * b := by
      rw [hX, hY]; linear_combination n * hu2
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · have e : X - n * u0 = -(2 * ε) * u1 + a := by rw [hX]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, hε, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg u1]
  · have e : Y - n * u1 = (2 * ε) * u0 + b := by rw [hY]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hε, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg u0]

/-- A plane vector with both coordinates at most `5/2` in absolute value has norm at most `5`. -/
theorem norm_le_five {v : Plane} (h0 : |v 0| ≤ 5 / 2) (h1 : |v 1| ≤ 5 / 2) : ‖v‖ ≤ 5 := by
  have hsq := Convex.norm_sq_eq v
  have a0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith [norm_nonneg v]

/-- **Two lattice points on the two sides of `u`.** For a unit vector `u` and `n ≥ 5` there are lattice points `q₀`,
`q₁` at distance at most `5` from `n u`, strictly on the two sides of the line of `u` (the cross products with `u`
have opposite signs), and at an angle below `45°` to it. -/
theorem exists_round_bracket (u : Plane) (hu : ‖u‖ = 1) (n : ℕ) (hn : 5 ≤ n) :
    ∃ q₀ q₁ : ℤ × ℤ, u 0 * (q₀.2 : ℝ) - u 1 * q₀.1 < 0 ∧ 0 < u 0 * (q₁.2 : ℝ) - u 1 * q₁.1 ∧
      -(u 0 * q₀.1 + u 1 * q₀.2) < u 0 * (q₀.2 : ℝ) - u 1 * q₀.1 ∧
      u 0 * (q₁.2 : ℝ) - u 1 * q₁.1 < u 0 * q₁.1 + u 1 * q₁.2 ∧
      ‖toPlane q₀ - (n : ℝ) • u‖ ≤ 5 ∧ ‖toPlane q₁ - (n : ℝ) • u‖ ≤ 5 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← Convex.norm_sq_eq, hu]; norm_num
  have hu0 : |u 0| ≤ 1 := hu ▸ Convex.abs_apply_le_norm u 0
  have hu1 : |u 1| ≤ 1 := hu ▸ Convex.abs_apply_le_norm u 1
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  -- rounding of the two target points
  have key : ∀ ε : ℝ, |ε| = 1 → ∃ q : ℤ × ℤ,
      |u 0 * (q.2 : ℝ) - u 1 * q.1 - 2 * ε| ≤ 1 ∧ |u 0 * (q.1 : ℝ) + u 1 * q.2 - n| ≤ 1 ∧
        ‖toPlane q - (n : ℝ) • u‖ ≤ 5 := by
    intro ε hε
    have ea := abs_sub_round ((n : ℝ) * u 0 - 2 * ε * u 1)
    have eb := abs_sub_round ((n : ℝ) * u 1 + 2 * ε * u 0)
    refine ⟨(round ((n : ℝ) * u 0 - 2 * ε * u 1), round ((n : ℝ) * u 1 + 2 * ε * u 0)), ?_⟩
    have := round_point_aux (u 0) (u 1) n ε
      ((round ((n : ℝ) * u 0 - 2 * ε * u 1) : ℤ) - ((n : ℝ) * u 0 - 2 * ε * u 1))
      ((round ((n : ℝ) * u 1 + 2 * ε * u 0) : ℤ) - ((n : ℝ) * u 1 + 2 * ε * u 0))
      (round ((n : ℝ) * u 0 - 2 * ε * u 1)) (round ((n : ℝ) * u 1 + 2 * ε * u 0)) hu2 hu0 hu1 hε
      (by rw [abs_sub_comm]; exact ea) (by rw [abs_sub_comm]; exact eb) (by ring) (by ring)
    obtain ⟨h1, h2, h3, h4⟩ := this
    refine ⟨h1, h2, norm_le_five ?_ ?_⟩
    · simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Shape.toPlane_apply_zero] using h3
    · simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Shape.toPlane_apply_one] using h4
  obtain ⟨q₀, a0, b0, c0⟩ := key (-1) (by norm_num)
  obtain ⟨q₁, a1, b1, c1⟩ := key 1 (by norm_num)
  have a0' := abs_le.1 a0
  have b0' := abs_le.1 b0
  have a1' := abs_le.1 a1
  have b1' := abs_le.1 b1
  refine ⟨q₀, q₁, ?_, ?_, ?_, ?_, c0, c1⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- **Two lattice directions bracketing `u`.** For a unit vector `u` and `δ > 0` there are nonzero lattice points `q₀`,
`q₁` whose directions are within `δ` of `u`, distinct, at an acute angle, with `u` a positive combination of them
(Part I, Section 7). -/
theorem exists_bracketing_directions (u : Plane) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : Fin 2 → ℤ × ℤ, (∀ i, q i ≠ 0) ∧ (∀ i, ‖unitDir (q i) - u‖ ≤ δ) ∧ unitDir (q 0) ≠ unitDir (q 1) ∧
      0 < inner ℝ (unitDir (q 0)) (unitDir (q 1)) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • unitDir (q 0) + c₂ • unitDir (q 1) := by
  obtain ⟨n, hn5, hnδ⟩ : ∃ n : ℕ, 5 ≤ n ∧ 10 / δ ≤ n :=
    ⟨max 5 ⌈10 / δ⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨q₀, q₁, hc0, hc1, hd0, hd1, hn0, hn1⟩ := exists_round_bracket u hu n hn5
  obtain ⟨hne, hin, c₁, c₂, hc₁, hc₂, hu'⟩ := bracket_of_cross u hu q₀ q₁ hc0 hc1 hd0 hd1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hclose : ∀ q : ℤ × ℤ, ‖toPlane q - (n : ℝ) • u‖ ≤ 5 → ‖unitDir q - u‖ ≤ δ := by
    intro q hq
    have hne' : (n : ℝ) • u ≠ 0 := smul_ne_zero hnpos.ne' (by rintro rfl; simp at hu)
    have h := R418.Trap.norm_unitDir_sub_le (a := toPlane q) hne'
    have hnu : ‖(n : ℝ) • u‖ = n := by
      rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hnpos, mul_one]
    rw [hnu, smul_smul, inv_mul_cancel₀ hnpos.ne', one_smul] at h
    refine le_trans h ?_
    rw [div_le_iff₀ hnpos]
    have : 10 ≤ δ * n := by rwa [div_le_iff₀ hδ, mul_comm] at hnδ
    nlinarith
  refine ⟨![q₀, q₁], ?_, ?_, hne, hin, c₁, c₂, hc₁, hc₂, hu'⟩
  · intro i
    fin_cases i
    · rintro h; simp only [Fin.zero_eta, Matrix.cons_val_zero] at h; subst h; simp at hc0
    · rintro h; simp only [Fin.mk_one, Matrix.cons_val_one] at h; subst h; simp at hc1
  · intro i
    fin_cases i
    · exact hclose q₀ hn0
    · exact hclose q₁ hn1

end AhlbergHoffman.Ordinary.OriginExcessAux
