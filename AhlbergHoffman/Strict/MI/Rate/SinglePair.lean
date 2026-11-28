/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.Optimization
public import AhlbergHoffman.Strict.MI.Clipping.Theorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-pair tails from the mean rate and asymmetric tails

A larger power absorbs both the mean error and the asymmetric threshold. The bounded-radius
cases are covered by one explicit increase of each probability constant.
-/

public noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem chi1_lt_chi {p : ℝ} (hp : 1 < p) : chi1 p < chi p := by
  unfold chi1 chi
  apply (lt_div_iff₀ (by linarith only [hp] : 0 < 7 + p)).2
  have hsq : 0 < (p - 1) ^ 2 := by
    rw [pow_two]
    exact mul_pos (sub_pos.2 hp) (sub_pos.2 hp)
  nlinarith only [hsq]

/-- Absorb the two source thresholds into the single tested power. -/
theorem exists_singlePair_threshold {p α C D : ℝ} (hp : 1 < p) (hα : chi p < α)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      D * (1 + R) ^ chi p + C * R ^ chi1 p ≤ R ^ α := by
  have ht := (tendsto_rpow_atTop (sub_pos.2 hα)).eventually
    (eventually_ge_atTop (D * 2 ^ chi p + C))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (ht.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max R₀ 1, le_max_right _ _, fun R hR => ?_⟩
  obtain ⟨hlarge, hR1⟩ := hR₀ R ((le_max_left _ _).trans hR)
  have hRpos := zero_lt_one.trans_le hR1
  have hbase : 1 + R ≤ 2 * R := by linarith only [hR1]
  have hpow := Real.rpow_le_rpow (by linarith only [hR1] : 0 ≤ 1 + R) hbase (chi_pos hp).le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le] at hpow
  have htail := Real.rpow_le_rpow_of_exponent_le hR1 (chi1_lt_chi hp).le
  calc D * (1 + R) ^ chi p + C * R ^ chi1 p
      ≤ D * (2 ^ chi p * R ^ chi p) + C * R ^ chi p :=
        add_le_add (mul_le_mul_of_nonneg_left hpow hD) (mul_le_mul_of_nonneg_left htail hC)
    _ = (D * 2 ^ chi p + C) * R ^ chi p := by ring
    _ ≤ R ^ (α - chi p) * R ^ chi p :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hRpos.le _)
    _ = R ^ α := by rw [← Real.rpow_add hRpos]; congr 1; ring

/-- The source's item 1, before its already-proved mean and tail producers are
applied. There are no unproved small-radius estimates in this implication. -/
theorem miSinglePair_of_mean_and_asymmetric_tails {P : Measure Config} [IsProbabilityMeasure P]
    (μ : PlaneNorm) {p : ℝ} (hp : 1 < p) (hmean : MIMean P μ p)
    (htail : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < meanPassageTime P z - C * latticeL1 z ^ chi1 p} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ))) ∧
      P {ω | meanPassageTime P z + C * latticeL1 z ^ chi1 p < (passageTime ω 0 z : ℝ)} ≤
        ENNReal.ofReal (C * latticeL1 z ^ (-gamma0 p))) :
    MISinglePair P μ p := by
  intro α hα _
  obtain ⟨D, hD, hmean⟩ := hmean
  obtain ⟨C, c, hC, hc, htail⟩ := htail
  obtain ⟨R₀, hR₀1, hthreshold⟩ := exists_singlePair_threshold hp hα hC.le hD.le
  let Cₗ := C + Real.exp (c * R₀ ^ (1 / 4 : ℝ))
  let Cᵤ := C + R₀ ^ gamma0 p
  have hR₀pos := zero_lt_one.trans_le hR₀1
  have hCₗ : 0 < Cₗ := by dsimp [Cₗ]; positivity
  have hCᵤ : 0 < Cᵤ := by dsimp [Cᵤ]; positivity
  have hCₗ' : C ≤ Cₗ := le_add_of_nonneg_right (Real.exp_nonneg _)
  have hCᵤ' : C ≤ Cᵤ := le_add_of_nonneg_right (Real.rpow_nonneg hR₀pos.le _)
  refine ⟨Cₗ, c, Cᵤ, hCₗ, hc, hCᵤ, fun z hz => ?_⟩
  let R := latticeL1 z
  have hR1 : 1 ≤ R := MI.one_le_latticeL1 hz
  have hRpos := zero_lt_one.trans_le hR1
  have hmean0 := (hmean z).1
  have hmeanR := (hmean z).2
  obtain ⟨hlower, hupper⟩ := htail z hz
  have hupper' : P {ω | μ.1 (toPlane z) + R ^ α < (passageTime ω 0 z : ℝ)} ≤
      ENNReal.ofReal (Cᵤ * R ^ (-gamma0 p)) := by
    by_cases hlarge : R₀ ≤ R
    · have hb := hthreshold R hlarge
      have hbudget : meanPassageTime P z - μ.1 (toPlane z) + C * R ^ chi1 p ≤ R ^ α :=
        (add_le_add hmeanR le_rfl).trans hb
      refine (measure_mono (fun ω hω => ?_)).trans (hupper.trans ?_)
      · change μ.1 (toPlane z) + R ^ α < (passageTime ω 0 z : ℝ) at hω
        change meanPassageTime P z + C * R ^ chi1 p < (passageTime ω 0 z : ℝ)
        linarith only [hω, hbudget]
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCᵤ'
          (Real.rpow_nonneg hRpos.le _))
    · have hsmall : R ≤ R₀ := (lt_of_not_ge hlarge).le
      have hpow := Real.rpow_le_rpow hRpos.le hsmall (gamma0_pos hp).le
      have hone : 1 ≤ R₀ ^ gamma0 p * R ^ (-gamma0 p) := by
        calc (1 : ℝ) = R ^ gamma0 p * R ^ (-gamma0 p) := by
              rw [← Real.rpow_add hRpos, add_neg_cancel, Real.rpow_zero]
          _ ≤ R₀ ^ gamma0 p * R ^ (-gamma0 p) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hRpos.le _)
      have hcoef : R₀ ^ gamma0 p ≤ Cᵤ := le_add_of_nonneg_left hC.le
      have hbound := hone.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hRpos.le _))
      exact prob_le_one.trans (ENNReal.one_le_ofReal.2 hbound)
  refine ⟨?_, by simpa only [gamma0, neg_div] using hupper'⟩
  by_cases hlarge : R₀ ≤ R
  · have hb := hthreshold R hlarge
    have hbudget : C * R ^ chi1 p ≤ R ^ α := by
      have hDterm : 0 ≤ D * (1 + R) ^ chi p := by positivity
      linarith only [hb, hDterm]
    refine (measure_mono (fun ω hω => ?_)).trans (hlower.trans ?_)
    · change (passageTime ω 0 z : ℝ) < μ.1 (toPlane z) - R ^ α at hω
      change (passageTime ω 0 z : ℝ) < meanPassageTime P z - C * R ^ chi1 p
      linarith only [hω, hbudget, hmean0]
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCₗ' (Real.exp_nonneg _))
  · have hsmall : R ≤ R₀ := (lt_of_not_ge hlarge).le
    have hpow := Real.rpow_le_rpow hRpos.le hsmall (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hexp : 1 ≤ Real.exp (c * R₀ ^ (1 / 4 : ℝ)) * Real.exp (-c * R ^ (1 / 4 : ℝ)) := by
      rw [← Real.exp_add]
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have hh := mul_le_mul_of_nonneg_left hpow hc.le
          linarith only [hh]
    have hcoef : Real.exp (c * R₀ ^ (1 / 4 : ℝ)) ≤ Cₗ := le_add_of_nonneg_left hC.le
    have hbound := hexp.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _))
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 hbound)

end AhlbergHoffman.Strict.Rate
