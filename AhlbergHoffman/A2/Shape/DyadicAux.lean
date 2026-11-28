/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.MomentsAux

/-!
# Helpers: passage times inside lattice squares

* Paths inside a square: for `x, w` in the square `Q = a + [0, L)²`, the path from `x` along its
  row to the column of `w` and then along that column gives `T(x, w) ≤ R(x₂) + C(w₁)`, where
  `R(b)` is the sum of the weights of the `L` horizontal edges `hEdge (a₁ + k, b)` and `C(c)` the
  sum of the `L` vertical edges `vEdge (c, a₂ + k)`, `k < L`; summing over `x, w ∈ Q` gives
  `∑_{x, w ∈ Q} T(x, w) ≤ L³ ∑_{z ∈ Q} (ω(hEdge z) + ω(vEdge z)) ≤ L³ ∑_{z ∈ Q} f_z`.
* The diameter of a dyadic square: the minimal average distance `A_Q` of a square
  of side `L = 2^i` satisfies `A_Q ≤ L⁻¹ ∑_Q f ≤ L^{1 - 2/p} E_Q^{1/p}` (paths inside a square and Hölder); a
  dyadic child `Q'` of `Q` has `T(v_{Q'}, v_Q) ≤ A_{Q'} + 4 A_Q`; along the dyadic chain from a
  point to `Q` this gives `T(x, v_Q) ≤ 5 ∑_{k ≤ j} 2^{kα} E_Q^{1/p}`, and the geometric series
  gives the constant `10 / (1 - 2^{-α})` for `T(x, y)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

theorem vertexWeight_nonneg (ω : Config) (z : ℤ × ℤ) : 0 ≤ vertexWeight ω z := by
  unfold vertexWeight
  positivity

theorem mem_square {a x : ℤ × ℤ} {L : ℕ} :
    x ∈ square a L ↔ a.1 ≤ x.1 ∧ x.1 < a.1 + L ∧ a.2 ≤ x.2 ∧ x.2 < a.2 + L := by
  simp only [square, Finset.mem_product, Finset.mem_Ico]
  tauto

theorem sum_Ico_int_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℤ → M) (A : ℤ) (L : ℕ) :
    ∑ c ∈ Finset.Ico A (A + L), g c = ∑ k ∈ Finset.range L, g (A + k) := by
  refine Finset.sum_bij' (fun c _ => (c - A).toNat) (fun k _ => A + k) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_Ico] at hc
    simp only [Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro c hc
    simp only [Finset.mem_Ico] at hc
    omega
  · intro k _
    simp
  · intro c hc
    simp only [Finset.mem_Ico] at hc
    congr 1
    omega

/-- Sums over a square as double sums over `range L`. -/
theorem sum_square {M : Type*} [AddCommMonoid M] (F : ℤ × ℤ → M) (a : ℤ × ℤ) (L : ℕ) :
    ∑ z ∈ square a L, F z = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, F (a.1 + i, a.2 + j) := by
  rw [square, Finset.sum_product, sum_Ico_int_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_Ico_int_eq_sum_range]

theorem card_square (a : ℤ × ℤ) (L : ℕ) : (square a L).card = L ^ 2 := by
  rw [square, Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp [sq]

/-- A horizontal segment: `T((c, b), (c + n, b)) ≤ ∑_{k < n} ω(hEdge (c + k, b))`. -/
theorem passageTime_hseg_le (ω : Config) (b c : ℤ) (n : ℕ) :
    (passageTime ω (c, b) (c + n, b) : ℝ) ≤ ∑ k ∈ Finset.range n, (ω (hEdge (c + k, b)) : ℝ) := by
  induction n with
  | zero => simp [Shape.passageTime_self]
  | succ n ih =>
    have h1 := Shape.passageTime_triangle ω (c, b) (c + n, b) (c + ((n + 1 : ℕ) : ℤ), b)
    have h2 := passageTime_le_hEdge ω (c + n, b)
    have e : (c + (n : ℤ), b) + (1, 0) = (c + ((n + 1 : ℕ) : ℤ), b) := by
      ext <;> simp [add_assoc]
    rw [e] at h2
    rw [Finset.sum_range_succ]
    have h1' : (passageTime ω (c, b) (c + ((n + 1 : ℕ) : ℤ), b) : ℝ) ≤
        passageTime ω (c, b) (c + n, b) + passageTime ω (c + n, b) (c + ((n + 1 : ℕ) : ℤ), b) := by
      exact_mod_cast h1
    have h2' : (passageTime ω (c + n, b) (c + ((n + 1 : ℕ) : ℤ), b) : ℝ) ≤ ω (hEdge (c + n, b)) := by
      exact_mod_cast h2
    linarith

/-- A vertical segment: `T((c, b), (c, b + n)) ≤ ∑_{k < n} ω(vEdge (c, b + k))`. -/
theorem passageTime_vseg_le (ω : Config) (c b : ℤ) (n : ℕ) :
    (passageTime ω (c, b) (c, b + n) : ℝ) ≤ ∑ k ∈ Finset.range n, (ω (vEdge (c, b + k)) : ℝ) := by
  induction n with
  | zero => simp [Shape.passageTime_self]
  | succ n ih =>
    have h1 := Shape.passageTime_triangle ω (c, b) (c, b + n) (c, b + ((n + 1 : ℕ) : ℤ))
    have h2 := passageTime_le_vEdge ω (c, b + n)
    have e : (c, b + (n : ℤ)) + (0, 1) = (c, b + ((n + 1 : ℕ) : ℤ)) := by
      ext <;> simp [add_assoc]
    rw [e] at h2
    rw [Finset.sum_range_succ]
    have h1' : (passageTime ω (c, b) (c, b + ((n + 1 : ℕ) : ℤ)) : ℝ) ≤
        passageTime ω (c, b) (c, b + n) + passageTime ω (c, b + n) (c, b + ((n + 1 : ℕ) : ℤ)) := by
      exact_mod_cast h1
    have h2' : (passageTime ω (c, b + n) (c, b + ((n + 1 : ℕ) : ℤ)) : ℝ) ≤ ω (vEdge (c, b + n)) := by
      exact_mod_cast h2
    linarith

/-- Inside a row of the square: `T((A + i, b), (A + i', b)) ≤ ∑_{k < L} ω(hEdge (A + k, b))`. -/
theorem passageTime_row_le (ω : Config) (A b : ℤ) {L i i' : ℕ} (hi : i < L) (hi' : i' < L) :
    (passageTime ω (A + i, b) (A + i', b) : ℝ) ≤
      ∑ k ∈ Finset.range L, (ω (hEdge (A + k, b)) : ℝ) := by
  have key : ∀ m n : ℕ, m + n < L → (passageTime ω (A + m, b) (A + (m + n : ℕ), b) : ℝ) ≤
      ∑ k ∈ Finset.range L, (ω (hEdge (A + k, b)) : ℝ) := by
    intro m n hmn
    have h := passageTime_hseg_le ω b (A + m) n
    have e : A + (m : ℤ) + n = A + ((m + n : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    refine h.trans ?_
    have hsub : Finset.Ico m (m + n) ⊆ Finset.range L := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    have e2 : ∑ k ∈ Finset.range n, (ω (hEdge (A + m + k, b)) : ℝ) =
        ∑ k ∈ Finset.Ico m (m + n), (ω (hEdge (A + k, b)) : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [add_assoc]
    rw [e2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _
  rcases le_total i i' with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key i n hi'
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Shape.passageTime_symm]
    exact key i' n hi

/-- Inside a column of the square: `T((c, B + j), (c, B + j')) ≤ ∑_{k < L} ω(vEdge (c, B + k))`. -/
theorem passageTime_col_le (ω : Config) (c B : ℤ) {L j j' : ℕ} (hj : j < L) (hj' : j' < L) :
    (passageTime ω (c, B + j) (c, B + j') : ℝ) ≤
      ∑ k ∈ Finset.range L, (ω (vEdge (c, B + k)) : ℝ) := by
  have key : ∀ m n : ℕ, m + n < L → (passageTime ω (c, B + m) (c, B + (m + n : ℕ)) : ℝ) ≤
      ∑ k ∈ Finset.range L, (ω (vEdge (c, B + k)) : ℝ) := by
    intro m n hmn
    have h := passageTime_vseg_le ω c (B + m) n
    have e : B + (m : ℤ) + n = B + ((m + n : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    refine h.trans ?_
    have hsub : Finset.Ico m (m + n) ⊆ Finset.range L := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    have e2 : ∑ k ∈ Finset.range n, (ω (vEdge (c, B + m + k)) : ℝ) =
        ∑ k ∈ Finset.Ico m (m + n), (ω (vEdge (c, B + k)) : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [add_assoc]
    rw [e2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _
  rcases le_total j j' with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key j n hj'
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Shape.passageTime_symm]
    exact key j' n hj

/-- **Paths inside a square (helper).** `∑_{x, w ∈ Q} T(x, w) ≤ L³ ∑_{z ∈ Q} f_z`. -/
theorem sum_sum_passageTime_square_le' (ω : Config) (a : ℤ × ℤ) (L : ℕ) :
    ∑ x ∈ square a L, ∑ w ∈ square a L, (passageTime ω x w : ℝ) ≤
      (L : ℝ) ^ 3 * ∑ z ∈ square a L, vertexWeight ω z := by
  set h : ℕ → ℝ := fun j => ∑ k ∈ Finset.range L, (ω (hEdge (a.1 + k, a.2 + j)) : ℝ) with hh
  set v : ℕ → ℝ := fun i => ∑ k ∈ Finset.range L, (ω (vEdge (a.1 + i, a.2 + k)) : ℝ) with hv
  have hpt : ∀ i j i' j' : ℕ, i < L → j < L → i' < L → j' < L →
      (passageTime ω (a.1 + i, a.2 + j) (a.1 + i', a.2 + j') : ℝ) ≤ h j + v i' := by
    intro i j i' j' hi hj hi' hj'
    have t := Shape.passageTime_triangle ω (a.1 + i, a.2 + j) (a.1 + i', a.2 + j)
      (a.1 + i', a.2 + j')
    have t' : (passageTime ω (a.1 + i, a.2 + j) (a.1 + i', a.2 + j') : ℝ) ≤
        passageTime ω (a.1 + i, a.2 + j) (a.1 + i', a.2 + j) +
          passageTime ω (a.1 + i', a.2 + j) (a.1 + i', a.2 + j') := by exact_mod_cast t
    have r := passageTime_row_le ω a.1 (a.2 + j) hi hi'
    have c := passageTime_col_le ω (a.1 + i') a.2 hj hj'
    simp only [hh, hv]
    linarith
  rw [sum_square, sum_square]
  simp_rw [sum_square]
  calc ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, ∑ i' ∈ Finset.range L,
        ∑ j' ∈ Finset.range L, (passageTime ω (a.1 + i, a.2 + j) (a.1 + i', a.2 + j') : ℝ)
      ≤ ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, ∑ i' ∈ Finset.range L,
        ∑ j' ∈ Finset.range L, (h j + v i') := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun i' hi' => Finset.sum_le_sum fun j' hj' => ?_
        simp only [Finset.mem_range] at hi hj hi' hj'
        exact hpt i j i' j' hi hj hi' hj'
    _ = (L : ℝ) ^ 3 * (∑ j ∈ Finset.range L, h j + ∑ i ∈ Finset.range L, v i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ (L : ℝ) ^ 3 * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          vertexWeight ω (a.1 + i, a.2 + j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have eh : ∑ j ∈ Finset.range L, h j = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
            (ω (hEdge (a.1 + i, a.2 + j)) : ℝ) := by
          simp only [hh]
          exact Finset.sum_comm
        rw [eh, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hv, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        unfold vertexWeight
        have := NNReal.coe_nonneg (ω (hEdge ((a.1 + i, a.2 + j) - (1, 0))))
        have := NNReal.coe_nonneg (ω (vEdge ((a.1 + i, a.2 + j) - (0, 1))))
        linarith

end AhlbergHoffman.A2
