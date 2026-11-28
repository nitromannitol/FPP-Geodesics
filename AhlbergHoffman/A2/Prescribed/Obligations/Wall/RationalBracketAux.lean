/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Statements.ToPlane

/-!
# Helpers for the rational bracketing of a direction

Part II, Section 3.2. Three independent pieces:

* a monotone period word for every primitive lattice vector (`bracket_exists_word`);
* the primitive part of a nonzero lattice vector (`bracket_exists_primitive_smul`);
* two lattice points `z₁, z₂` near `N u ∓ 2 u⊥`, for `N` large, bracketing the unit vector `u`
  (`bracket_lattice_pair`), obtained by coordinatewise rounding and Cramer's rule.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-! ### Monotone period words -/

/-- Writing `a` as its absolute value times its sign (with sign `1` at `0`). -/
theorem bracket_natAbs_mul_sign (a : ℤ) : (a.natAbs : ℤ) * (if 0 ≤ a then 1 else -1) = a := by
  split_ifs with h
  · simp [Int.natAbs_of_nonneg h]
  · have h' : a ≤ 0 := by omega
    simp [Int.ofNat_natAbs_of_nonpos h']

/-- Every primitive lattice vector `q` is the displacement of a period word: `|q₁|` steps
`(sgn q₁, 0)` followed by `|q₂|` steps `(0, sgn q₂)` (`sgn 0 := 1`). -/
theorem bracket_exists_word {q : ℤ × ℤ} (hq : IsPrimitiveVec q) :
    ∃ w : List (ℤ × ℤ), IsPeriodWord w ∧ w.sum = q := by
  set σ₁ : ℤ := if 0 ≤ q.1 then 1 else -1 with hσ₁
  set σ₂ : ℤ := if 0 ≤ q.2 then 1 else -1 with hσ₂
  have hsum : (List.replicate q.1.natAbs (σ₁, (0 : ℤ)) ++
      List.replicate q.2.natAbs ((0 : ℤ), σ₂)).sum = q := by
    rw [List.sum_append, List.sum_replicate, List.sum_replicate]
    have h1 := bracket_natAbs_mul_sign q.1
    have h2 := bracket_natAbs_mul_sign q.2
    ext
    · simpa [hσ₁] using h1
    · simpa [hσ₂] using h2
  have hσ₁' : σ₁ = 1 ∨ σ₁ = -1 := by
    rw [hσ₁]; split_ifs <;> simp
  have hσ₂' : σ₂ = 1 ∨ σ₂ = -1 := by
    rw [hσ₂]; split_ifs <;> simp
  refine ⟨_, ⟨?_, ⟨σ₁, σ₂, hσ₁', hσ₂', ?_⟩, ?_⟩, hsum⟩
  · intro h
    rw [h] at hsum
    have h0 : q = 0 := hsum.symm
    subst h0
    simp [IsPrimitiveVec] at hq
  · intro s hs
    simp only [List.mem_append, List.mem_replicate] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hsum]; exact hq

/-! ### The primitive part of a nonzero vector -/

/-- A nonzero lattice vector is a positive integer multiple of a primitive one. -/
theorem bracket_exists_primitive_smul {z : ℤ × ℤ} (hz : z ≠ 0) :
    ∃ (g : ℕ) (q : ℤ × ℤ), 0 < g ∧ IsPrimitiveVec q ∧ z = g • q := by
  have hg : 0 < Int.gcd z.1 z.2 := by
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact hz (Prod.ext h.1 h.2)
  refine ⟨Int.gcd z.1 z.2, (z.1 / Int.gcd z.1 z.2, z.2 / Int.gcd z.1 z.2), hg,
    Int.gcd_div_gcd_div_gcd hg, ?_⟩
  ext
  · simp only [Prod.smul_fst]
    rw [nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left z.1 z.2)).symm
  · simp only [Prod.smul_snd]
    rw [nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right z.1 z.2)).symm

/-- `toPlane` commutes with multiplication by a natural number. -/
theorem bracket_toPlane_nsmul (g : ℕ) (q : ℤ × ℤ) : toPlane (g • q) = (g : ℝ) • toPlane q := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- `dotZ` of two natural multiples. -/
theorem bracket_dotZ_nsmul (g₁ g₂ : ℕ) (q₁ q₂ : ℤ × ℤ) :
    dotZ (g₁ • q₁) (g₂ • q₂) = ((g₁ * g₂ : ℕ) : ℤ) * dotZ q₁ q₂ := by
  simp only [dotZ, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

/-- The determinant of two natural multiples. -/
theorem bracket_det_nsmul (g₁ g₂ : ℕ) (q₁ q₂ : ℤ × ℤ) :
    (g₁ • q₁).1 * (g₂ • q₂).2 - (g₁ • q₁).2 * (g₂ • q₂).1 =
      ((g₁ * g₂ : ℕ) : ℤ) * (q₁.1 * q₂.2 - q₁.2 * q₂.1) := by
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

/-- A positive multiple does not change the direction. -/
theorem bracket_inv_norm_smul {g : ℝ} (hg : 0 < g) (w : Plane) :
    (‖g • w‖)⁻¹ • (g • w) = (‖w‖)⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hg.le, mul_inv, smul_smul]
  congr 1
  field_simp

/-! ### Rounding and the unit vector -/

/-- The squared Euclidean norm in coordinates. -/
theorem bracket_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Coordinatewise rounding. -/
theorem bracket_round_sq (x₀ x₁ : ℝ) :
    ∃ z : ℤ × ℤ, ((z.1 : ℝ) - x₀) ^ 2 + ((z.2 : ℝ) - x₁) ^ 2 ≤ 1 / 2 := by
  refine ⟨(round x₀, round x₁), ?_⟩
  have h0 := abs_le.mp (abs_sub_round x₀)
  have h1 := abs_le.mp (abs_sub_round x₁)
  simp only
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- Cauchy–Schwarz for the dot and cross products with a unit vector. -/
theorem bracket_dot_cross_le {a b e₀ e₁ : ℝ} (hu : a ^ 2 + b ^ 2 = 1) (he : e₀ ^ 2 + e₁ ^ 2 ≤ 1) :
    |a * e₀ + b * e₁| ≤ 1 ∧ |a * e₁ - b * e₀| ≤ 1 := by
  have key : (a * e₀ + b * e₁) ^ 2 + (a * e₁ - b * e₀) ^ 2 ≤ 1 := by
    have : (a * e₀ + b * e₁) ^ 2 + (a * e₁ - b * e₀) ^ 2 = (a ^ 2 + b ^ 2) * (e₀ ^ 2 + e₁ ^ 2) := by
      ring
    rw [this, hu]
    linarith
  exact ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a * e₁ - b * e₀)]),
    (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a * e₀ + b * e₁)])⟩

/-- A lattice point whose components along `u` and `u⊥ = (-u₁, u₀)` are within `1` of `N` and `c`. -/
theorem bracket_point {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (N c : ℝ) :
    ∃ z : ℤ × ℤ, |u 0 * z.1 + u 1 * z.2 - N| ≤ 1 ∧ |u 0 * z.2 - u 1 * z.1 - c| ≤ 1 := by
  obtain ⟨z, hz⟩ := bracket_round_sq (N * u 0 - c * u 1) (N * u 1 + c * u 0)
  obtain ⟨h1, h2⟩ := bracket_dot_cross_le hu
    (e₀ := (z.1 : ℝ) - (N * u 0 - c * u 1)) (e₁ := (z.2 : ℝ) - (N * u 1 + c * u 0))
    (by linarith)
  refine ⟨z, ?_, ?_⟩
  · convert h1 using 2
    linear_combination N * hu
  · convert h2 using 2
    linear_combination c * hu

/-- The distance from a lattice point to `N u` in terms of its components along `u` and `u⊥`. -/
theorem bracket_norm_sub_le {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (z : ℤ × ℤ) {N c : ℝ}
    (ha : |u 0 * z.1 + u 1 * z.2 - N| ≤ 1) (hb : |u 0 * z.2 - u 1 * z.1 - c| ≤ 1)
    (hc : |c| ≤ 2) : ‖toPlane z - N • u‖ ≤ 4 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hA : u 0 * ((z.1 : ℝ) - N * u 0) + u 1 * ((z.2 : ℝ) - N * u 1) =
      u 0 * z.1 + u 1 * z.2 - N := by
    linear_combination (-N) * hu
  have hB : u 0 * ((z.2 : ℝ) - N * u 1) - u 1 * ((z.1 : ℝ) - N * u 0) =
      u 0 * z.2 - u 1 * z.1 := by
    ring
  have hd : ((z.1 : ℝ) - N * u 0) ^ 2 + ((z.2 : ℝ) - N * u 1) ^ 2 =
      (u 0 * z.1 + u 1 * z.2 - N) ^ 2 + (u 0 * z.2 - u 1 * z.1) ^ 2 := by
    calc _ = (u 0 ^ 2 + u 1 ^ 2) * (((z.1 : ℝ) - N * u 0) ^ 2 + ((z.2 : ℝ) - N * u 1) ^ 2) := by
          rw [hu, one_mul]
      _ = (u 0 * ((z.1 : ℝ) - N * u 0) + u 1 * ((z.2 : ℝ) - N * u 1)) ^ 2 +
          (u 0 * ((z.2 : ℝ) - N * u 1) - u 1 * ((z.1 : ℝ) - N * u 0)) ^ 2 := by ring
      _ = _ := by rw [hA, hB]
  have hsq : ‖toPlane z - N • u‖ ^ 2 ≤ 16 := by
    rw [bracket_norm_sq]
    have t0 : toPlane z 0 = z.1 := by simp [toPlane]
    have t1 : toPlane z 1 = z.2 := by simp [toPlane]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, t0, t1]
    rw [hd]
    nlinarith [ha'.1, ha'.2, hb'.1, hb'.2, hc'.1, hc'.2]
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (toPlane z - N • u)]

/-- Normalizing a vector `w` close to `N u` gives a vector close to `u`. -/
theorem bracket_direction_le {u : Plane} (hu : ‖u‖ = 1) (w : Plane) {N : ℝ} (hN : 0 < N) :
    ‖(‖w‖)⁻¹ • w - u‖ ≤ 2 * ‖w - N • u‖ / N := by
  have hsplit : (‖w‖)⁻¹ • w - u = ((‖w‖)⁻¹ - N⁻¹) • w + N⁻¹ • (w - N • u) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN.ne', one_smul, sub_smul]
    abel
  have h2 : ‖N⁻¹ • (w - N • u)‖ = ‖w - N • u‖ / N := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), inv_mul_eq_div]
  have h1 : ‖((‖w‖)⁻¹ - N⁻¹) • w‖ ≤ ‖w - N • u‖ / N := by
    by_cases hw : w = 0
    · subst hw
      simp only [smul_zero, norm_zero]
      positivity
    · have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hnu : ‖N • u‖ = N := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hN.le]
      have htri : |N - ‖w‖| ≤ ‖w - N • u‖ := by
        have := abs_norm_sub_norm_le (N • u) w
        rw [hnu] at this
        rwa [norm_sub_rev] at this
      rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
      have e : ((‖w‖)⁻¹ - N⁻¹) * ‖w‖ = (N - ‖w‖) / N := by
        field_simp
      rw [e, abs_div, abs_of_pos hN]
      exact div_le_div_of_nonneg_right htri hN.le
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [h2]
  have : 2 * ‖w - N • u‖ / N = ‖w - N • u‖ / N + ‖w - N • u‖ / N := by ring
  linarith

/-- The normalized direction of a lattice point with components `(a, b)` along `(u, u⊥)`, where `a`
is within `1` of `N`, is within `8 / N` of `u`. -/
theorem bracket_direction_close {u : Plane} (hu : ‖u‖ = 1) (z : ℤ × ℤ) {N c δ : ℝ} (hδ : 0 < δ)
    (hNδ : 8 / δ < N) (hN : 0 < N)
    (ha : |u 0 * z.1 + u 1 * z.2 - N| ≤ 1) (hb : |u 0 * z.2 - u 1 * z.1 - c| ≤ 1)
    (hc : |c| ≤ 2) : ‖(‖toPlane z‖)⁻¹ • toPlane z - u‖ < δ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← bracket_norm_sq, hu]; norm_num
  have h4 := bracket_norm_sub_le hu2 z ha hb hc
  have h := bracket_direction_le hu (toPlane z) hN
  refine h.trans_lt ?_
  rw [div_lt_iff₀ hN]
  rw [div_lt_iff₀ hδ] at hNδ
  nlinarith

/-! ### The bracketing pair of lattice points -/

theorem bracket_toPlane_apply_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by
  simp [toPlane]

theorem bracket_toPlane_apply_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by
  simp [toPlane]

/-- **Two lattice points bracketing a unit vector.** For `N` large, the lattice points nearest to
`N u - 2 u⊥` and `N u + 2 u⊥` have positive dot product and determinant, their directions are within
`δ` of `u`, and `u` is a positive combination of them (Cramer's rule). -/
theorem bracket_lattice_pair {u : Plane} (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₁ z₂ : ℤ × ℤ, 0 < dotZ z₁ z₂ ∧ 0 < z₁.1 * z₂.2 - z₁.2 * z₂.1 ∧
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane z₁ + t • toPlane z₂) ∧
      ‖(‖toPlane z₁‖)⁻¹ • toPlane z₁ - u‖ < δ ∧ ‖(‖toPlane z₂‖)⁻¹ • toPlane z₂ - u‖ < δ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← bracket_norm_sq, hu]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (max 5 (8 / δ))
  have hN5 : (5 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNδ : 8 / δ < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨z₁, ha₁, hb₁⟩ := bracket_point hu2 (N : ℝ) (-2)
  obtain ⟨z₂, ha₂, hb₂⟩ := bracket_point hu2 (N : ℝ) 2
  have hc₁ : |(-2 : ℝ)| ≤ 2 := by norm_num
  have hc₂ : |(2 : ℝ)| ≤ 2 := by norm_num
  have ha₁' := abs_le.mp ha₁
  have hb₁' := abs_le.mp hb₁
  have ha₂' := abs_le.mp ha₂
  have hb₂' := abs_le.mp hb₂
  have hD : (z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1 =
      (u 0 * z₁.1 + u 1 * z₁.2) * (u 0 * z₂.2 - u 1 * z₂.1) -
        (u 0 * z₁.2 - u 1 * z₁.1) * (u 0 * z₂.1 + u 1 * z₂.2) := by
    linear_combination (-((z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1)) * hu2
  have hP : (z₁.1 : ℝ) * z₂.1 + z₁.2 * z₂.2 =
      (u 0 * z₁.1 + u 1 * z₁.2) * (u 0 * z₂.1 + u 1 * z₂.2) +
        (u 0 * z₁.2 - u 1 * z₁.1) * (u 0 * z₂.2 - u 1 * z₂.1) := by
    linear_combination (-((z₁.1 : ℝ) * z₂.1 + z₁.2 * z₂.2)) * hu2
  have hDpos : (0 : ℝ) < (z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1 := by
    rw [hD]
    nlinarith [ha₁'.1, ha₁'.2, ha₂'.1, ha₂'.2, hb₁'.1, hb₁'.2, hb₂'.1, hb₂'.2]
  have hPpos : (0 : ℝ) < (z₁.1 : ℝ) * z₂.1 + z₁.2 * z₂.2 := by
    rw [hP]
    nlinarith [ha₁'.1, ha₁'.2, ha₂'.1, ha₂'.2, hb₁'.1, hb₁'.2, hb₂'.1, hb₂'.2]
  have hDne : (z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1 ≠ 0 := hDpos.ne'
  refine ⟨z₁, z₂, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < (dotZ z₁ z₂ : ℝ) := by simpa [dotZ] using hPpos
    exact_mod_cast this
  · exact_mod_cast hDpos
  · refine ⟨(u 0 * z₂.2 - u 1 * z₂.1) / ((z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1),
      -(u 0 * z₁.2 - u 1 * z₁.1) / ((z₁.1 : ℝ) * z₂.2 - z₁.2 * z₂.1), ?_, ?_, ?_⟩
    · exact div_pos (by linarith [hb₂'.1]) hDpos
    · exact div_pos (by linarith [hb₁'.2]) hDpos
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          bracket_toPlane_apply_zero]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hDne]
        ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          bracket_toPlane_apply_one]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hDne]
        ring
  · exact bracket_direction_close hu z₁ hδ hNδ hNpos ha₁ hb₁ hc₁
  · exact bracket_direction_close hu z₂ hδ hNδ hNpos ha₂ hb₂ hc₂

end AhlbergHoffman.A2.Prescribed
