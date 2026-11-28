/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.SkeletonProbability
public import AhlbergHoffman.Strict.MI.Rate.Optimization
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choosing sufficiently large skeleton scales

The branching factor is `16 r exp (-(c/2) r^(1/8))`; its convergence to zero is deterministic.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem tendsto_polynomial_stretchedExp (D a : ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => D * (n : ℝ) ^ a * Real.exp (-c * (n : ℝ) ^ γ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / γ) c hc).comp
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)
  have heq : ∀ n : ℕ, ((n : ℝ) ^ γ) ^ (a / γ) = (n : ℝ) ^ a := by
    intro n
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  simpa only [Function.comp_apply, heq, mul_zero, mul_assoc] using h.const_mul D

/-- The asymmetric tail supplies all the one-portion bounds and a summable
branching factor at every sufficiently large integer scale. -/
theorem eventually_good_skeleton_scales {P : Measure Config} (g : (ℤ × ℤ) → ℝ)
    {p C c : ℝ} (hp₂ : p ≤ 2) (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ y : ℤ × ℤ, y ≠ 0 →
      P {ω | (passageTime ω 0 y : ℝ) < g y - C * latticeL1 y ^ chi1 p} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 y ^ (1 / 4 : ℝ)))) :
    ∀ᶠ r : ℕ in atTop, 0 < r ∧
      (∀ y ∈ displacementSphere r,
        P {ω | (passageTime ω 0 y : ℝ) < g y - C * (2 * (r : ℝ)) ^ chi1 p} ≤
          ENNReal.ofReal (Real.exp (-((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ))))) ∧
      2 * (displacementSphere r).card *
        Real.exp (-((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)) * (r : ℝ) ^ (-(1 / 8 : ℝ))) < Real.exp (-2) := by
  have hhalf : 0 < c / 2 := by positivity
  have hsmall := (tendsto_polynomial_stretchedExp C 0 hhalf (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hbase := (tendsto_polynomial_stretchedExp 16 1 hhalf (by norm_num : (0 : ℝ) < 1 / 8)).eventually
    (gt_mem_nhds (Real.exp_pos (-2)))
  filter_upwards [hsmall, hbase, eventually_ge_atTop 1] with r hsmall hbase hr
  have hr0 : 0 < r := hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hχ₁ : 0 ≤ chi1 p := by unfold chi1; linarith only [hp₂]
  refine ⟨hr0, ?_, ?_⟩
  · intro y hy
    obtain ⟨hlo, hhi⟩ := latticeL1_mem_displacementSphere hr0 hy
    have hy0 : y ≠ 0 := by
      intro heq
      subst y
      simp [latticeL1, planeL1, toPlane] at hlo
      omega
    have hthreshold : C * latticeL1 y ^ chi1 p ≤ C * (2 * (r : ℝ)) ^ chi1 p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (latticeL1_nonneg y) hhi hχ₁) hC.le
    refine (measure_mono (fun ω hω => hω.trans_le (sub_le_sub_left hthreshold _))).trans
      ((htail y hy0).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hpw := Real.rpow_le_rpow hrpos.le hlo (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hpw (neg_nonpos.2 hc.le))
    calc C * Real.exp (-c * latticeL1 y ^ (1 / 4 : ℝ))
        ≤ C * Real.exp (-c * (r : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hexp hC.le
      _ = (C * Real.exp (-(c / 2) * (r : ℝ) ^ (1 / 4 : ℝ))) *
          Real.exp (-(c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ))) := by
        have hh : C * Real.exp (-(c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 := by
          simpa only [Real.rpow_zero, mul_one] using hsmall.le
        simpa only [one_mul, neg_mul] using
          mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
  · rw [card_displacementSphere hr0]
    have heq : (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (-(1 / 8 : ℝ)) =
        (r : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hrpos]; norm_num
    have heq' : -((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)) * (r : ℝ) ^ (-(1 / 8 : ℝ)) =
        -(c / 2) * (r : ℝ) ^ (1 / 8 : ℝ) := by rw [neg_mul, mul_assoc, heq]; ring
    rw [heq']
    push_cast
    simpa only [Real.rpow_one, show (2 : ℝ) * (8 * r) = 16 * r by ring] using hbase

/-- The two per-portion errors have the same decay exponent after division by `r`. -/
theorem skeleton_error_le {p C m r : ℝ} (hp₂ : p ≤ 2)
    (hm : 0 ≤ m) (hr : 1 ≤ r) :
    C * (2 * r) ^ chi1 p + (2 * m * r) * r ^ (-(1 / 8 : ℝ)) ≤
      r * (C * 2 ^ chi1 p + 2 * m) * r ^ (-gamma0 p) := by
  have hrpos := zero_lt_one.trans_le hr
  have hγ : gamma0 p ≤ 1 / 8 := by unfold gamma0; linarith only [hp₂]
  have he : r ^ (-(1 / 8 : ℝ)) ≤ r ^ (-gamma0 p) :=
    Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hγ)
  have hχ : chi1 p = 1 + -gamma0 p := by unfold chi1 gamma0; ring
  have hpow : r ^ chi1 p = r * r ^ (-gamma0 p) := by rw [hχ, Real.rpow_add hrpos, Real.rpow_one]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrpos.le, hpow]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * m * r by positivity)
  nlinarith only [hh]

end AhlbergHoffman.Strict.Rate
