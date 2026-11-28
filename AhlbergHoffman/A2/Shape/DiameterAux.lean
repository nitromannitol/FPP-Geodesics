/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.DyadicAux
public import Mathlib.Analysis.MeanInequalities

/-!
# Helper: the diameter of a dyadic square

For the square `Q = square a (2^i)`:

* `center ω a i` is a point `v_Q ∈ Q` minimizing `∑_{w ∈ Q} T(v, w)`, and
  `avgDist ω a i = A_Q = |Q|⁻¹ ∑_{w ∈ Q} T(v_Q, w)`;
* `avgDist_le`: `A_Q ≤ (2^i)^{1 - 2/p} E_Q^{1/p}` (paths inside a square and Hölder);
* `passageTime_center_le`: for a dyadic child `Q'`, `T(v_{Q'}, v_Q) ≤ A_{Q'} + 4 A_Q`;
* `passageTime_le_center`: `T(x, v_Q) ≤ 5 ∑_{k ≤ i} (2^k)^α E_Q^{1/p}` along the dyadic chain;
* `sum_rpow_le`: `∑_{k ≤ j} (2^k)^α ≤ (2^j)^α / (1 - 2^{-α})`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

theorem square_nonempty (a : ℤ × ℤ) (i : ℕ) : (square a (2 ^ i)).Nonempty := by
  have h : (0 : ℤ) < ((2 ^ i : ℕ) : ℤ) := by positivity
  exact ⟨a, mem_square.2 ⟨le_rfl, by linarith, le_rfl, by linarith⟩⟩

theorem card_square_pow (a : ℤ × ℤ) (i : ℕ) : ((square a (2 ^ i)).card : ℝ) = (4 : ℝ) ^ i := by
  rw [card_square]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- `∑_{w ∈ Q} T(v, w)`. -/
noncomputable def distSum (ω : Config) (Q : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℝ :=
  ∑ w ∈ Q, (passageTime ω v w : ℝ)

theorem exists_center (ω : Config) (a : ℤ × ℤ) (i : ℕ) :
    ∃ c ∈ square a (2 ^ i), ∀ v ∈ square a (2 ^ i),
      distSum ω (square a (2 ^ i)) c ≤ distSum ω (square a (2 ^ i)) v :=
  (square a (2 ^ i)).exists_min_image _ (square_nonempty a i)

/-- A point of `Q` minimizing the sum of the passage times to the points of `Q`. -/
noncomputable def center (ω : Config) (a : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  (exists_center ω a i).choose

theorem center_mem (ω : Config) (a : ℤ × ℤ) (i : ℕ) : center ω a i ∈ square a (2 ^ i) :=
  (exists_center ω a i).choose_spec.1

theorem center_le (ω : Config) (a : ℤ × ℤ) (i : ℕ) {v : ℤ × ℤ} (hv : v ∈ square a (2 ^ i)) :
    distSum ω (square a (2 ^ i)) (center ω a i) ≤ distSum ω (square a (2 ^ i)) v :=
  (exists_center ω a i).choose_spec.2 v hv

/-- The minimal average distance `A_Q = |Q|⁻¹ ∑_{w ∈ Q} T(v_Q, w)`. -/
noncomputable def avgDist (ω : Config) (a : ℤ × ℤ) (i : ℕ) : ℝ :=
  distSum ω (square a (2 ^ i)) (center ω a i) / (4 : ℝ) ^ i

/-- The energy `E_Q = ∑_{z ∈ Q} f_z^p`. -/
noncomputable def energy (ω : Config) (p : ℝ) (Q : Finset (ℤ × ℤ)) : ℝ :=
  ∑ z ∈ Q, vertexWeight ω z ^ p

theorem energy_nonneg (ω : Config) (p : ℝ) (Q : Finset (ℤ × ℤ)) : 0 ≤ energy ω p Q :=
  Finset.sum_nonneg fun z _ => Real.rpow_nonneg (vertexWeight_nonneg ω z) p

theorem energy_mono (ω : Config) (p : ℝ) {Q Q' : Finset (ℤ × ℤ)} (h : Q' ⊆ Q) :
    energy ω p Q' ≤ energy ω p Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun z _ _ => Real.rpow_nonneg (vertexWeight_nonneg ω z) p

/-- **The square average** `A_Q ≤ (2^i)^{1 - 2/p} E_Q^{1/p}` (paths inside a square and Hölder). -/
theorem avgDist_le (ω : Config) {p : ℝ} (hp : 2 < p) (a : ℤ × ℤ) (i : ℕ) :
    avgDist ω a i ≤ ((2 : ℝ) ^ i) ^ (1 - 2 / p) * energy ω p (square a (2 ^ i)) ^ (1 / p) := by
  set Q := square a (2 ^ i) with hQ
  set ℓ : ℝ := (2 : ℝ) ^ i with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have h4 : (4 : ℝ) ^ i = ℓ ^ 2 := by
    rw [hℓdef, ← pow_mul, mul_comm, pow_mul]
    norm_num
  -- the minimum is at most the mean
  have h1 : (4 : ℝ) ^ i * distSum ω Q (center ω a i) ≤ ∑ v ∈ Q, distSum ω Q v := by
    rw [← card_square_pow a i, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => center_le ω a i hv
  -- paths inside a square
  have h2 : ∑ v ∈ Q, distSum ω Q v ≤ ℓ ^ 3 * ∑ z ∈ Q, vertexWeight ω z := by
    have h := sum_sum_passageTime_square_le' ω a (2 ^ i)
    push_cast at h
    exact h
  -- Hölder
  have h3 : ∑ z ∈ Q, vertexWeight ω z ≤ energy ω p Q ^ (1 / p) * (ℓ ^ 2) ^ (1 - 1 / p) := by
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent (by linarith)
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Q) (f := fun z => vertexWeight ω z)
      (g := fun _ => (1 : ℝ)) hpq (fun z _ => vertexWeight_nonneg ω z) (fun _ _ => zero_le_one)
    simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h
    rw [card_square_pow, h4] at h
    have e : 1 / (p / (p - 1)) = 1 - 1 / p := by
      field_simp
    rw [e] at h
    exact h
  -- combine
  have hsum0 : 0 ≤ ∑ z ∈ Q, vertexWeight ω z := Finset.sum_nonneg fun z _ => vertexWeight_nonneg ω z
  have h5 : distSum ω Q (center ω a i) ≤ ℓ * ∑ z ∈ Q, vertexWeight ω z := by
    rw [h4] at h1
    have : ℓ ^ 2 * distSum ω Q (center ω a i) ≤ ℓ ^ 2 * (ℓ * ∑ z ∈ Q, vertexWeight ω z) := by
      calc ℓ ^ 2 * distSum ω Q (center ω a i) ≤ ℓ ^ 3 * ∑ z ∈ Q, vertexWeight ω z := h1.trans h2
        _ = ℓ ^ 2 * (ℓ * ∑ z ∈ Q, vertexWeight ω z) := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hpow : (ℓ ^ 2) ^ (1 - 1 / p) / ℓ = ℓ ^ (1 - 2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le, ← Real.rpow_sub_one hℓ.ne']
    congr 1
    push_cast
    ring
  unfold avgDist
  rw [← hQ, h4, div_le_iff₀ (by positivity)]
  calc distSum ω Q (center ω a i) ≤ ℓ * ∑ z ∈ Q, vertexWeight ω z := h5
    _ ≤ ℓ * (energy ω p Q ^ (1 / p) * (ℓ ^ 2) ^ (1 - 1 / p)) :=
        mul_le_mul_of_nonneg_left h3 hℓ.le
    _ = (ℓ ^ 2) ^ (1 - 1 / p) / ℓ * energy ω p Q ^ (1 / p) * ℓ ^ 2 := by
        field_simp
    _ = ℓ ^ (1 - 2 / p) * energy ω p Q ^ (1 / p) * ℓ ^ 2 := by rw [hpow]

/-- **Parent and child**: `T(v_{Q'}, v_Q) ≤ A_{Q'} + 4 A_Q` for a child `Q'` of `Q`. -/
theorem passageTime_center_le (ω : Config) (a a' : ℤ × ℤ) (i : ℕ)
    (hsub : square a' (2 ^ i) ⊆ square a (2 ^ (i + 1))) :
    (passageTime ω (center ω a' i) (center ω a (i + 1)) : ℝ) ≤
      avgDist ω a' i + 4 * avgDist ω a (i + 1) := by
  set c' := center ω a' i with hc'
  set c := center ω a (i + 1) with hc
  have hpt : ∀ w, (passageTime ω c' c : ℝ) ≤ passageTime ω c' w + passageTime ω c w := by
    intro w
    have h := Shape.passageTime_triangle ω c' w c
    rw [Shape.passageTime_symm ω w c] at h
    exact_mod_cast h
  have hsum : (4 : ℝ) ^ i * (passageTime ω c' c : ℝ) ≤
      distSum ω (square a' (2 ^ i)) c' + distSum ω (square a (2 ^ (i + 1))) c := by
    calc (4 : ℝ) ^ i * (passageTime ω c' c : ℝ)
        = ∑ _w ∈ square a' (2 ^ i), (passageTime ω c' c : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_square_pow]
      _ ≤ ∑ w ∈ square a' (2 ^ i), ((passageTime ω c' w : ℝ) + passageTime ω c w) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = distSum ω (square a' (2 ^ i)) c' + ∑ w ∈ square a' (2 ^ i), (passageTime ω c w : ℝ) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ ≤ distSum ω (square a' (2 ^ i)) c' + distSum ω (square a (2 ^ (i + 1))) c := by
          refine add_le_add_right ?_ _
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _
  have h4 : (0 : ℝ) < 4 ^ i := by positivity
  have e1 : avgDist ω a' i = distSum ω (square a' (2 ^ i)) c' / (4 : ℝ) ^ i := rfl
  have e2 : 4 * avgDist ω a (i + 1) = distSum ω (square a (2 ^ (i + 1))) c / (4 : ℝ) ^ i := by
    show 4 * (distSum ω (square a (2 ^ (i + 1))) c / (4 : ℝ) ^ (i + 1)) = _
    rw [pow_succ (4 : ℝ) i]
    field_simp
  rw [e1, e2, ← add_div, le_div_iff₀ h4, mul_comm]
  exact hsum

/-- Every point of a square of side `2L` lies in one of its four children of side `L`. -/
theorem exists_child (a x : ℤ × ℤ) (L : ℕ) (hx : x ∈ square a (2 * L)) :
    ∃ a', square a' L ⊆ square a (2 * L) ∧ x ∈ square a' L := by
  rw [mem_square] at hx
  push_cast at hx
  refine ⟨(if x.1 < a.1 + L then a.1 else a.1 + L, if x.2 < a.2 + L then a.2 else a.2 + L), ?_, ?_⟩
  · intro y hy
    rw [mem_square] at hy ⊢
    push_cast
    split_ifs at hy <;> omega
  · rw [mem_square]
    split_ifs <;> omega

theorem rpow_two_pow_mono {α : ℝ} (hα : 0 ≤ α) {i j : ℕ} (hij : i ≤ j) :
    ((2 : ℝ) ^ i) ^ α ≤ ((2 : ℝ) ^ j) ^ α :=
  Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hij) hα

/-- **The dyadic chain**: `T(x, v_Q) ≤ 5 ∑_{k ≤ i} (2^k)^α E_Q^{1/p}`. -/
theorem passageTime_le_center (ω : Config) {p : ℝ} (hp : 2 < p) :
    ∀ (i : ℕ) (a x : ℤ × ℤ), x ∈ square a (2 ^ i) →
      (passageTime ω x (center ω a i) : ℝ) ≤
        5 * (∑ k ∈ Finset.range (i + 1), ((2 : ℝ) ^ k) ^ (1 - 2 / p)) *
          energy ω p (square a (2 ^ i)) ^ (1 / p)
  | 0, a, x, hx => by
    have hsq : ∀ y, y ∈ square a (2 ^ 0) → y = a := by
      intro y hy
      rw [mem_square] at hy
      push_cast at hy
      ext <;> omega
    rw [hsq x hx, hsq _ (center_mem ω a 0), Shape.passageTime_self, NNReal.coe_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (energy_nonneg ω p _) _)
  | i + 1, a, x, hx => by
    have hα : 0 ≤ 1 - 2 / p := by
      have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
      linarith
    rw [pow_succ, mul_comm] at hx
    obtain ⟨a', hsub, hx'⟩ := exists_child a x (2 ^ i) hx
    rw [mul_comm, ← pow_succ] at hsub
    have ih := passageTime_le_center ω hp i a' x hx'
    have hpc := passageTime_center_le ω a a' i hsub
    have hav1 := avgDist_le ω hp a' i
    have hav2 := avgDist_le ω hp a (i + 1)
    set X := energy ω p (square a' (2 ^ i)) ^ (1 / p) with hX
    set Y := energy ω p (square a (2 ^ (i + 1))) ^ (1 / p) with hY
    have hX0 : 0 ≤ X := Real.rpow_nonneg (energy_nonneg ω p _) _
    have hXY : X ≤ Y := Real.rpow_le_rpow (energy_nonneg ω p _) (energy_mono ω p hsub)
      (by positivity)
    set S := ∑ k ∈ Finset.range (i + 1), ((2 : ℝ) ^ k) ^ (1 - 2 / p) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by positivity) _
    set u := ((2 : ℝ) ^ i) ^ (1 - 2 / p) with hu
    set v := ((2 : ℝ) ^ (i + 1)) ^ (1 - 2 / p) with hv
    have huv : u ≤ v := rpow_two_pow_mono hα (Nat.le_succ i)
    have hv0 : 0 ≤ v := Real.rpow_nonneg (by positivity) _
    have hS' : ∑ k ∈ Finset.range (i + 1 + 1), ((2 : ℝ) ^ k) ^ (1 - 2 / p) = S + v := by
      rw [Finset.sum_range_succ]
    rw [hS']
    have t := Shape.passageTime_triangle ω x (center ω a' i) (center ω a (i + 1))
    have t' : (passageTime ω x (center ω a (i + 1)) : ℝ) ≤
        passageTime ω x (center ω a' i) + passageTime ω (center ω a' i) (center ω a (i + 1)) := by
      exact_mod_cast t
    have m1 : 5 * S * X ≤ 5 * S * Y := mul_le_mul_of_nonneg_left hXY (by positivity)
    have m2 : u * X ≤ v * Y := mul_le_mul huv hXY hX0 hv0
    nlinarith

/-- **The geometric series** `∑_{k ≤ j} (2^k)^α ≤ (2^j)^α / (1 - 2^{-α})`. -/
theorem sum_rpow_le {α : ℝ} (hα : 0 < α) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k) ^ α ≤ ((2 : ℝ) ^ j) ^ α / (1 - (2 : ℝ) ^ (-α)) := by
  have hpow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ α = ((2 : ℝ) ^ α) ^ k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  set r : ℝ := (2 : ℝ) ^ α with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hα
  have hneg : (2 : ℝ) ^ (-α) = r⁻¹ := Real.rpow_neg (by norm_num) α
  simp only [hpow]
  rw [hneg]
  have hden : 1 - r⁻¹ = (r - 1) / r := by
    field_simp
  rw [hden, div_div_eq_mul_div]
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), r ^ k ≤ r ^ n * r / (r - 1) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      rw [le_div_iff₀ (by linarith)]
      linarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hr0 : r - 1 ≠ 0 := by linarith
      have e : r ^ (n + 1) * r / (r - 1) = r ^ n * r / (r - 1) + r ^ (n + 1) := by
        field_simp
        ring
      rw [e]
      linarith
  exact key j

/-- **The diameter of a dyadic square** (helper). -/
theorem passageTime_le_of_mem_square' {p : ℝ} (hp : 2 < p) (ω : Config) (a : ℤ × ℤ) (j : ℕ)
    {x y : ℤ × ℤ} (hx : x ∈ square a (2 ^ j)) (hy : y ∈ square a (2 ^ j)) :
    (passageTime ω x y : ℝ) ≤
      10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((2 : ℝ) ^ j) ^ (1 - 2 / p) *
        (∑ z ∈ square a (2 ^ j), vertexWeight ω z ^ p) ^ (1 / p) := by
  have hα : 0 < 1 - 2 / p := by
    have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  have h1 := passageTime_le_center ω hp j a x hx
  have h2 := passageTime_le_center ω hp j a y hy
  have hS := sum_rpow_le hα j
  have t := Shape.passageTime_triangle ω x (center ω a j) y
  rw [Shape.passageTime_symm ω (center ω a j) y] at t
  have t' : (passageTime ω x y : ℝ) ≤
      passageTime ω x (center ω a j) + passageTime ω y (center ω a j) := by exact_mod_cast t
  set E := energy ω p (square a (2 ^ j)) ^ (1 / p) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (energy_nonneg ω p _) _
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 / p)) := by
    have : (2 : ℝ) ^ (-(1 - 2 / p)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hfin : 10 * (∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k) ^ (1 - 2 / p)) * E ≤
      10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((2 : ℝ) ^ j) ^ (1 - 2 / p) * E := by
    have := mul_le_mul_of_nonneg_right hS hE0
    have e : 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((2 : ℝ) ^ j) ^ (1 - 2 / p) * E =
        10 * (((2 : ℝ) ^ j) ^ (1 - 2 / p) / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * E) := by ring
    rw [e]
    nlinarith
  calc (passageTime ω x y : ℝ) ≤ 10 * (∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k) ^ (1 - 2 / p)) * E := by
        linarith
    _ ≤ _ := hfin

end AhlbergHoffman.A2
