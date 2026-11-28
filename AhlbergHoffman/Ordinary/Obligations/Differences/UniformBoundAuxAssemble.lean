/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBoundAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBoundAuxDensity

/-!
# The one-sided uniform bound from the box estimate and the density of passing sites

Source: Part I, Section 7 and (7.4). In an environment satisfying the box shape
estimate (M) and the density of the passing sites of the upper error (`ae_density`), for every `A` and `ε > 0` and all
large `R`, every `E_z(a, b)` with `a, b` in the box of half-width `A R` and every terminal `z` is at most `ε R`.
Take a passing `c` within `δ R` of `a`; additivity at the same `z` gives
`E_z(a, b) = E_z(a, c) + E_z(c, b) ≤ T(a, c) + μ(c - a) + ε' |b - c| + K`.
-/

public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.UniformBoundAux

/-- The one-sided bound from a passing site `c` near `a`: additivity at the same `z`, `E_z(a, c) ≤ T(a, c) + μ(c - a)`,
and the passing bound at `c`. -/
theorem errTerm_le_of_near (μ : PlaneNorm) (ω : Config) {C η ε' K : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v, μ.1 v ≤ C * ‖v‖) (hε' : 0 ≤ ε') {a b c z : ℤ × ℤ} {A R k : ℕ}
    (ha : Shape.supNorm a ≤ A * R) (hb : Shape.supNorm b ≤ A * R) (hca : Shape.supNorm (c - a) ≤ k)
    (hkR : k ≤ R) (hshape : (passageTime ω a c : ℝ) ≤ μ.1 (toPlane (c - a)) + η)
    (hgood : errTerm μ ω c b z ≤ ε' * ‖toPlane (b - c)‖ + K) :
    errTerm μ ω a b z ≤ η + 4 * C * k + ε' * (2 * (2 * A + 1) * R) + K := by
  have hca' : (Shape.supNorm (c - a) : ℝ) ≤ k := by exact_mod_cast hca
  have hsc : Shape.supNorm c ≤ A * R + k := by
    have := R418.supNorm_add_le (c - a) a
    rw [sub_add_cancel] at this
    omega
  have hsbc : Shape.supNorm (b - c) ≤ A * R + (A * R + k) := by
    have := R418.supNorm_add_le b (-c)
    rw [R418.supNorm_neg, ← sub_eq_add_neg] at this
    omega
  have hμ : μ.1 (toPlane (c - a)) ≤ 2 * C * k := by
    have h1 := hC (toPlane (c - a))
    have h2 := R418.norm_toPlane_le_two_mul_supNorm (c - a)
    calc μ.1 (toPlane (c - a)) ≤ C * ‖toPlane (c - a)‖ := h1
      _ ≤ C * (2 * k) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hC0
      _ = 2 * C * k := by ring
  have hbc : ‖toPlane (b - c)‖ ≤ 2 * (2 * A + 1) * R := by
    have h2 := R418.norm_toPlane_le_two_mul_supNorm (b - c)
    have h3 : (Shape.supNorm (b - c) : ℝ) ≤ (A * R + (A * R + k) : ℕ) := by exact_mod_cast hsbc
    have h4 : (k : ℝ) ≤ R := by exact_mod_cast hkR
    push_cast at h3
    nlinarith
  have h1 := errTerm_le μ ω a c z
  have h2 := mul_le_mul_of_nonneg_left hbc hε'
  rw [errTerm_add μ ω a b c z]
  linarith

/-- A passing site within `k` of `a` exists in the box of half-width `(A + 1) R + k`, when `R ≤ (j + 1) k`, `1 ≤ k`
and the density of failing sites is at most `1 / (N² + 1)` with `N = 2 (A + 1) (j + 1) + 3`. -/
theorem exists_passing_near {bad : ℤ × ℤ → Prop} [DecidablePred bad] {A j R k r₀ : ℕ} {a : ℤ × ℤ}
    (hcount : ∀ r ≥ r₀, (((Shape.box r).filter bad).card : ℝ) ≤
      1 / (((((2 * (A + 1) * (j + 1) + 3) ^ 2 : ℕ)) : ℝ) + 1) * (2 * r + 1) ^ 2)
    (ha : Shape.supNorm a ≤ A * R) (hr₀ : r₀ ≤ R) (hkpos : 1 ≤ k) (hRk : R ≤ (j + 1) * k) :
    ∃ p, ¬ bad p ∧ Shape.supNorm (p - a) ≤ k := by
  set N : ℕ := 2 * (A + 1) * (j + 1) + 3 with hN
  have hs : 2 * ((A + 1) * R + k) + 1 ≤ N * k := by
    have h1 : (A + 1) * R ≤ (A + 1) * ((j + 1) * k) := Nat.mul_le_mul_left _ hRk
    have h2 : 2 * ((A + 1) * ((j + 1) * k)) = 2 * (A + 1) * (j + 1) * k := by ring
    have h3 : N * k = 2 * (A + 1) * (j + 1) * k + 3 * k := by rw [hN]; ring
    omega
  refine exists_good_near (a := a) (s := (A + 1) * R + k) (k := k) hcount
    (by nlinarith [Nat.mul_le_mul_right R (Nat.le_succ A)]) (by nlinarith) ?_
  have hs' : (2 * (((A + 1) * R + k : ℕ) : ℝ) + 1) ≤ N * k := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ 2 * (((A + 1) * R + k : ℕ) : ℝ) + 1 := by positivity
  have h1 : (2 * (((A + 1) * R + k : ℕ) : ℝ) + 1) ^ 2 ≤ ((N : ℝ) * k) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hNpos : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) + 1 := by positivity
  have hkpos' : (0 : ℝ) < k := by exact_mod_cast hkpos
  calc 1 / (((N ^ 2 : ℕ) : ℝ) + 1) * (2 * (((A + 1) * R + k : ℕ) : ℝ) + 1) ^ 2
      ≤ 1 / (((N ^ 2 : ℕ) : ℝ) + 1) * (((N : ℝ) * k) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < (k : ℝ) ^ 2 := by
        rw [one_div, inv_mul_lt_iff₀ hNpos, mul_pow]
        push_cast
        nlinarith [pow_pos hkpos' 2, sq_nonneg (N : ℝ)]
    _ ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith

/-- The scale parameters: `δ = 1 / (j + 1)` and `ε' = 1 / (m + 1)` with `4 C δ ≤ ε / 8` and
`ε' · 2 (2 A + 1) ≤ ε / 4`. -/
theorem exists_params {C : ℝ} (hC0 : 0 ≤ C) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j m : ℕ, 4 * C * (1 / ((j : ℝ) + 1)) ≤ ε / 8 ∧ 1 / ((m : ℝ) + 1) * (2 * (2 * A + 1)) ≤ ε / 4 := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / (32 * (C + 1)) by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * (4 * ((A : ℝ) + 1) + 2)) by positivity)
  refine ⟨j, m, ?_, ?_⟩
  · have h2 : 1 / ((j : ℝ) + 1) * (32 * (C + 1)) < ε := by rwa [lt_div_iff₀ (by positivity)] at hj
    nlinarith [mul_nonneg hC0 (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1))]
  · have h1 : 1 / ((m : ℝ) + 1) * (4 * ((A : ℝ) + 1) + 2) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right hm.le (by positivity : (0 : ℝ) ≤ 4 * ((A : ℝ) + 1) + 2)
      have h2 : ε / (4 * (4 * ((A : ℝ) + 1) + 2)) * (4 * ((A : ℝ) + 1) + 2) = ε / 4 := by
        field_simp
      linarith
    have h4 := mul_le_mul_of_nonneg_left (by linarith : 2 * (2 * (A : ℝ) + 1) ≤ 4 * ((A : ℝ) + 1) + 2)
      (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
    linarith

/-- The radius `k = ⌈R / (j + 1)⌉`: `1 ≤ k ≤ R`, `R ≤ (j + 1) k` and `k < R / (j + 1) + 1`. -/
theorem exists_radius (j : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ R ∧ R ≤ (j + 1) * k ∧ (k : ℝ) < 1 / ((j : ℝ) + 1) * R + 1 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hk1 : δ * R ≤ (⌈δ * R⌉₊ : ℕ) := Nat.le_ceil _
  refine ⟨⌈δ * R⌉₊, ?_, Nat.ceil_le.2 (by simpa using mul_le_mul_of_nonneg_right hδ1 hRpos.le), ?_,
    Nat.ceil_lt_add_one (by positivity)⟩
  · refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    have : (0 : ℝ) < δ * R := by positivity
    rw [h] at hk1
    simp at hk1
    linarith
  · have := mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    rw [hδ, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have h' : (R : ℝ) ≤ (((j + 1) * ⌈δ * R⌉₊ : ℕ) : ℝ) := by
      push_cast
      exact this
    exact_mod_cast h'

/-- The final arithmetic: the four contributions add up to at most `ε R`. -/
theorem final_arith {C ε δ ε' K R k η : ℝ} {A : ℝ} (hC0 : 0 ≤ C) (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδC : 4 * C * δ ≤ ε / 8)
    (hεm : ε' * (2 * (2 * A + 1)) ≤ ε / 4) (hRK : 4 * C + K ≤ ε / 4 * R) (hk : k < δ * R + 1)
    (hη : η = ε / 8 * R) :
    η + 4 * C * k + ε' * (2 * (2 * A + 1) * R) + K ≤ ε * R := by
  have h2 : 4 * C * δ * R ≤ ε / 8 * R := mul_le_mul_of_nonneg_right hδC hR
  have h3 := mul_le_mul_of_nonneg_right hεm hR
  have h4 : 4 * C * k ≤ 4 * C * δ * R + 4 * C := by nlinarith
  have h5 := mul_nonneg hε hR
  rw [hη]
  nlinarith

open Classical in
/-- **The one-sided uniform bound** (Part I, Section 7 and (7.4)): see the module docstring. -/
theorem eventually_errTerm_le (μ : PlaneNorm) (ω : Config)
    (hbox : ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ C * m → (Shape.supNorm y : ℝ) ≤ C * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m)
    (hdens : ∀ m n : ℕ, ∃ K : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (((Shape.box r).filter fun p => R418.envAct p ω ∉ goodSet μ (1 / ((m : ℝ) + 1)) (K : ℝ)).card : ℝ) ≤
        1 / ((n : ℝ) + 1) * (2 * r + 1) ^ 2)
    (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ a b z : ℤ × ℤ, Shape.supNorm a ≤ A * R → Shape.supNorm b ≤ A * R →
      errTerm μ ω a b z ≤ ε * R := by
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  obtain ⟨j, m, hδC, hεm⟩ := exists_params hC0 A hε
  obtain ⟨K, r₀, hr₀⟩ := hdens m ((2 * (A + 1) * (j + 1) + 3) ^ 2)
  have hbox' := hbox (A + 2) (ε / 8) (by positivity)
  filter_upwards [hbox', eventually_ge_atTop (max 1 r₀), eventually_ge_atTop ⌈(4 * C + K) * 4 / ε⌉₊]
    with R hbR hR1 hRK a b z ha hb
  have hR1' : 1 ≤ R := (le_max_left _ _).trans hR1
  have hRr : r₀ ≤ R := (le_max_right _ _).trans hR1
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1'
  have hRK' : (4 * C + K) * 4 / ε ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hRK)
  have hRK'' : 4 * C + K ≤ ε / 4 * R := by
    rw [div_le_iff₀ hε] at hRK'
    linarith
  obtain ⟨k, hkpos, hkR, hRk, hk⟩ := exists_radius j hR1'
  -- a passing site near `a`
  obtain ⟨c, hcgood, hca⟩ := exists_passing_near
    (bad := fun p => R418.envAct p ω ∉ goodSet μ (1 / ((m : ℝ) + 1)) (K : ℝ)) (a := a)
    (A := A) (j := j) (R := R) (k := k) hr₀ ha hRr hkpos hRk
  have hcgood' : R418.envAct c ω ∈ goodSet μ (1 / ((m : ℝ) + 1)) (K : ℝ) := not_not.1 hcgood
  have hgood := errTerm_le_of_envAct hcgood' b z
  have hsc : Shape.supNorm c ≤ A * R + k := by
    have := R418.supNorm_add_le (c - a) a
    rw [sub_add_cancel] at this
    omega
  have hsa2 : Shape.supNorm a ≤ (A + 2) * R := by
    have : A * R ≤ (A + 2) * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hsc2 : Shape.supNorm c ≤ (A + 2) * R := by
    have : (A + 2) * R = A * R + 2 * R := by ring
    omega
  have hshape : (passageTime ω a c : ℝ) ≤ μ.1 (toPlane (c - a)) + ε / 8 * R := by
    have h := hbR a c (by exact_mod_cast hsa2) (by exact_mod_cast hsc2)
    rw [← R418.toPlane_sub] at h
    have := (abs_le.1 h).2
    linarith
  have hmain := errTerm_le_of_near μ ω (η := ε / 8 * R) hC0 hC (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
    ha hb hca hkR hshape hgood
  exact hmain.trans (final_arith hC0 hε.le hRpos.le hδC hεm hRK'' hk rfl)

end AhlbergHoffman.Ordinary.UniformBoundAux
