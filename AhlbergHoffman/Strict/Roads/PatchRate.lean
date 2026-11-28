/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PatchLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The polynomial rate of the patch restriction loss

A linear baseline length and a linear
escape threshold turn the length tail into `n^(1-p)` and the mean loss into
`n^((3-p)/2)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Roads

theorem eventually_exp_neg_mul_le_rpow (p a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-a * x) ≤ x ^ (1 - p) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1) a ha
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hh := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le (1 - p))
  have he : x ^ (p - 1) * x ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hx0]
    simp only [sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have he' : (x ^ (p - 1) * Real.exp (-a * x)) * x ^ (1 - p) = Real.exp (-a * x) := by
    rw [mul_right_comm, he, one_mul]
  rwa [he', one_mul] at hh

theorem exists_length_tail_rate {p a b C c : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) (hC : 0 < C) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ L m : ℝ,
      0 ≤ L → L ≤ b * n → a * n ≤ m →
        C * L * m ^ (-p) + C * Real.exp (-c * m) ≤ A * (n : ℝ) ^ (1 - p) := by
  let A := C * b * a ^ (-p) + C
  refine ⟨A, add_pos_of_nonneg_of_pos (by positivity) hC, ?_⟩
  have hexp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_exp_neg_mul_le_rpow p (c * a) (mul_pos hc ha))
  filter_upwards [hexp, eventually_ge_atTop (1 : ℕ)] with n hExp hn L m hL0 hL hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (a * (n : ℝ)) ^ (-p) ≥ m ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos ha hn0) hm (neg_nonpos.mpr hp.le)
  have hpow : (n : ℝ) * (n : ℝ) ^ (-p) = (n : ℝ) ^ (1 - p) := by
    simpa only [Real.rpow_one, sub_eq_add_neg] using (Real.rpow_add hn0 1 (-p)).symm
  have hExp' : Real.exp (-c * m) ≤ (n : ℝ) ^ (1 - p) :=
    (Real.exp_le_exp.mpr (show -c * m ≤ -(c * a) * (n : ℝ) by nlinarith only [hm, hc])).trans hExp
  calc
    _ ≤ C * (b * n) * (a * (n : ℝ)) ^ (-p) + C * (n : ℝ) ^ (1 - p) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hL hC.le) hmn
        (Real.rpow_nonneg (by linarith only [hm, mul_pos ha hn0]) _) (by positivity))
        (mul_le_mul_of_nonneg_left hExp' hC.le)
    _ = _ := by
      rw [Real.mul_rpow ha.le hn0.le]
      calc
        _ = C * b * a ^ (-p) * ((n : ℝ) * (n : ℝ) ^ (-p)) + C * (n : ℝ) ^ (1 - p) := by ring
        _ = _ := by rw [hpow]; ring

theorem linear_mul_sqrt_rpow (D b A n p : ℝ) (hA : 0 ≤ A) (hn : 0 < n) :
    D * (b * n) * Real.sqrt (A * n ^ (1 - p)) =
      (D * b * Real.sqrt A) * n ^ ((3 - p) / 2) := by
  rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow (n ^ (1 - p)), ← Real.rpow_mul hn.le]
  have he : n * n ^ ((1 - p) * (1 / 2)) = n ^ ((3 - p) / 2) := by
    calc
      _ = n ^ (1 + (1 - p) * (1 / 2)) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hn 1 ((1 - p) * (1 / 2))).symm
      _ = _ := by congr 1; ring
  calc
    _ = (D * b * Real.sqrt A) * (n * n ^ ((1 - p) * (1 / 2))) := by ring
    _ = _ := by rw [he]

theorem exists_patch_polynomial_bound {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (z : ℤ × ℤ), z ≠ 0 → ∀ (R : ℝ) (m : ℕ),
          ‖frame.toContinuousLinearMap‖ * (latticeL1 z + 9) ≤ R →
          ‖frame.toContinuousLinearMap‖ * m ≤ R → K * latticeL1 z ≤ m →
          latticeL1 z ≤ b * n → a * n ≤ m →
          ∃ hV : Nonempty (RestrictedPath (obliqueBall frame 0 R) 0 z),
            letI := hV
            Integrable (fun ω => (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ)) P ∧
            (∫ ω, (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ) -
              (passageTime ω 0 z : ℝ) ∂P) ≤ A * (n : ℝ) ^ ((3 - p) / 2) := by
  obtain ⟨K, C, c, D, hK, hC, hc, hD, hbound⟩ :=
    exists_patch_restriction_bound hPF hp hp₂ hMoment hAtom hμ
  refine ⟨K, hK, fun a b ha hb => ?_⟩
  obtain ⟨A, hA, htail⟩ := exists_length_tail_rate (zero_lt_one.trans hp) ha hb hC hc
  refine ⟨D * b * Real.sqrt A + 1, by positivity, ?_⟩
  filter_upwards [htail, eventually_ge_atTop (1 : ℕ)] with n hn hn1 frame z hz R m hR hm hKm hL hmn
  obtain ⟨hV, hi, he⟩ := hbound frame z hz R m hR hm hKm
  have := hV
  refine ⟨hV, hi, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 ≤ latticeL1 z := by unfold latticeL1 planeL1; positivity
  calc
    _ ≤ D * latticeL1 z * Real.sqrt
        (C * latticeL1 z * (m : ℝ) ^ (-p) + C * Real.exp (-c * m)) := he
    _ ≤ D * (b * n) * Real.sqrt (A * (n : ℝ) ^ (1 - p)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL hD)
        (Real.sqrt_le_sqrt (hn (latticeL1 z) m hL0 hL hmn))
        (Real.sqrt_nonneg _) (mul_nonneg hD (by positivity))
    _ = (D * b * Real.sqrt A) * (n : ℝ) ^ ((3 - p) / 2) :=
      linear_mul_sqrt_rpow D b A n p hA.le hn0
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hn0.le _)

end AhlbergHoffman.Strict.Roads
