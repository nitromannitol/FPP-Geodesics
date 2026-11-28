/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Cover
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Numerical facts for the deficient-path lemma

* `GP.ex_le`: the cell excess is at most `c_E j w_j`;
* `GP.Etot_le`: the total excess from level `J` is at most `120 c_E 2^k (3/4)^J`;
* `exists_lin_le_pow`: `C n + C ≤ c 2^n` eventually.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

theorem nat_le_two_mul_pow (j : ℕ) : (j : ℝ) ≤ 2 * (3 / 2) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
    push_cast
    calc (j : ℝ) + 1 ≤ 2 * (3 / 2) ^ j + (3 / 2) ^ j := by linarith
      _ = 2 * (3 / 2) ^ (j + 1) := by rw [pow_succ]; ring

theorem exists_lin_le_pow (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, C * n + C ≤ c * 2 ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds
    (show (0 : ℝ) < c / (2 * |C| + 1) by positivity)))
  refine ⟨N₁ + 1, fun n hn => ?_⟩
  have h := hN₁ n (by omega)
  simp only [pow_one] at h
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ h2 (by positivity)] at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hC : C * n + C ≤ 2 * |C| * n := by
    have := le_abs_self C
    have : C ≤ |C| * n := by nlinarith [abs_nonneg C]
    nlinarith [abs_nonneg C]
  nlinarith [abs_nonneg C]

namespace GP

variable {G : GP}

/-- The cell excess is linear in the level. -/
theorem ex_le (hK : 0 ≤ G.Kc) (hcq : 1 ≤ G.cq) {j : ℕ} (hj : 1 ≤ j) :
    G.ex j ≤ (G.Kc + 2 * G.M * (2772 * G.cq + 32)) * j * G.w j := by
  have hw : (1 : ℝ) ≤ G.w j := by
    have : 1 ≤ G.w j := by unfold w; exact Nat.one_le_two_pow
    exact_mod_cast this
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hcqR : (1 : ℝ) ≤ G.cq := by exact_mod_cast hcq
  have hM : (0 : ℝ) ≤ G.M := G.M.2
  have hV : (G.V j : ℝ) ≤ 42 * G.cq * j * G.w j := by
    simp only [V, T]; push_cast
    have hw0 : (0 : ℝ) ≤ G.w j := by positivity
    have hcj : (1 : ℝ) ≤ G.cq * j := by nlinarith
    have : 12 * (G.w j : ℝ) ≤ 12 * (G.cq * j) * G.w j := by
      have := mul_le_mul_of_nonneg_right hcj hw0; linarith
    nlinarith
  have hjw : (1 : ℝ) ≤ j * G.w j := by nlinarith
  have hcjw : (0 : ℝ) ≤ G.cq * (j * G.w j) := by positivity
  unfold ex
  have h1 : G.Kc * G.w j ≤ G.Kc * (j * G.w j) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK
  have h2 : (66 * (G.V j : ℝ) + 32) ≤ (2772 * G.cq + 32) * (j * G.w j) := by nlinarith
  have h3 : 2 * (G.M * (66 * (G.V j : ℝ) + 32)) ≤ 2 * (G.M * ((2772 * G.cq + 32) * (j * G.w j))) := by
    gcongr
  calc G.Kc * G.w j + 2 * (G.M * (66 * (G.V j : ℝ) + 32))
      ≤ G.Kc * (j * G.w j) + 2 * (G.M * ((2772 * G.cq + 32) * (j * G.w j))) := by linarith
    _ = _ := by ring

/-- **The total excess** from level `J`. -/
theorem Etot_le (hK : 0 ≤ G.Kc) (hcq : 1 ≤ G.cq) {J jm : ℕ} (hJ : 1 ≤ J) (hjm : jm ≤ G.k) :
    MChain.Etot G.ex J jm ≤
      120 * (G.Kc + 2 * G.M * (2772 * G.cq + 32)) * 2 ^ G.k * (3 / 4) ^ J := by
  set cE := G.Kc + 2 * G.M * (2772 * G.cq + 32) with hcE
  have hcE0 : 0 ≤ cE := by have : (0 : ℝ) ≤ G.M := G.M.2; positivity
  have hterm : ∀ j ∈ Finset.Icc J jm, 15 * G.ex j ≤ 30 * cE * 2 ^ G.k * (3 / 4) ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := ex_le hK hcq (j := j) (by omega)
    have hw : (G.w j : ℝ) = 2 ^ G.k * (1 / 2) ^ j := by
      simp only [w]; push_cast
      rw [div_pow, one_pow, ← div_eq_mul_one_div, eq_div_iff (by positivity), ← pow_add]
      congr 1; omega
    have hj2 := nat_le_two_mul_pow j
    have e : (3 / 2 : ℝ) ^ j * (1 / 2) ^ j = (3 / 4) ^ j := by rw [← mul_pow]; norm_num
    rw [hw] at h1
    have h2k : (0 : ℝ) ≤ 2 ^ G.k := by positivity
    have hh : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    calc 15 * G.ex j ≤ 15 * (cE * j * (2 ^ G.k * (1 / 2) ^ j)) := by linarith
      _ ≤ 15 * (cE * (2 * (3 / 2) ^ j) * (2 ^ G.k * (1 / 2) ^ j)) := by gcongr
      _ = 30 * cE * 2 ^ G.k * ((3 / 2) ^ j * (1 / 2) ^ j) := by ring
      _ = _ := by rw [e]
  unfold MChain.Etot
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.Icc J jm, (3 / 4 : ℝ) ^ i ≤ (3 / 4) ^ J / (1 - 3 / 4) := by
    have e : Finset.Icc J jm = Finset.Ico J (jm + 1) := rfl
    rw [e]; exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ≤ 30 * cE * 2 ^ G.k := by positivity
  calc 30 * cE * 2 ^ G.k * ∑ i ∈ Finset.Icc J jm, (3 / 4 : ℝ) ^ i
      ≤ 30 * cE * 2 ^ G.k * ((3 / 4) ^ J / (1 - 3 / 4)) := mul_le_mul_of_nonneg_left hg h0
    _ = _ := by ring

end GP

end AhlbergHoffman.R413
