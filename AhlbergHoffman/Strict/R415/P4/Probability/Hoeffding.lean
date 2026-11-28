/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! # Bounded-variable concentration for a fixed selection

Only textbook Hoeffding
concentration and finite unions are used.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]

theorem bounded_centered_subgaussian (X : Ω → ℝ) (hX : Measurable X) (B : ℝ≥0)
    (hB : ∀ ω, |X ω| ≤ B) :
    HasSubgaussianMGF (fun ω => X ω - ∫ ω, X ω ∂Q) (B ^ 2) Q := by
  have hc : ((‖(B : ℝ) - -(B : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = B ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (add_nonneg B.coe_nonneg B.coe_nonneg)]
    ring
  rw [← hc]
  exact hasSubgaussianMGF_of_mem_Icc hX.aemeasurable
    (ae_of_all _ fun ω => abs_le.1 (hB ω))

/-- A two-sided bound, with no independence assumptions between any other
variables in the environment. -/
theorem independent_bounded_sum_tail {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    (hind : iIndepFun X Q) (hX : ∀ i, Measurable (X i)) (B : ℝ≥0)
    (hB : ∀ i ω, |X i ω| ≤ B) {a : ℝ} (ha : 0 ≤ a) :
    Q {ω | a < |∑ i, (X i ω - ∫ ω, X i ω ∂Q)|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * Fintype.card ι * (B : ℝ) ^ 2))) := by
  classical
  let Z i ω := X i ω - ∫ ω, X i ω ∂Q
  have hZ : iIndepFun Z Q := hind.comp (fun i x => x - ∫ ω, X i ω ∂Q)
    (fun _ => measurable_id.sub_const _)
  have hsg : HasSubgaussianMGF (fun ω => ∑ i, Z i ω)
      (∑ _ : ι, B ^ 2) Q :=
    HasSubgaussianMGF.sum_of_iIndepFun hZ (fun i _ => bounded_centered_subgaussian Q (X i) (hX i) B (hB i))
  have hp := hsg.measure_ge_le ha
  have hn := hsg.neg.measure_ge_le ha
  have hpos : Q {ω | a ≤ ∑ i, Z i ω} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * Fintype.card ι * (B : ℝ) ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Measure.real, sum_const, card_univ, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, mul_assoc] using hp
  have hneg : Q {ω | a ≤ -(∑ i, Z i ω)} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * Fintype.card ι * (B : ℝ) ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Measure.real, Pi.neg_apply, sum_const, card_univ, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, mul_assoc] using hn
  calc Q {ω | a < |∑ i, (X i ω - ∫ ω, X i ω ∂Q)|}
      ≤ Q ({ω | a ≤ ∑ i, Z i ω} ∪ {ω | a ≤ -(∑ i, Z i ω)}) := by
        apply measure_mono
        intro ω hω
        change a < |∑ i, Z i ω| at hω
        rcases lt_abs.1 hω with hp | hn
        · exact Or.inl hp.le
        · exact Or.inr hn.le
    _ ≤ Q {ω | a ≤ ∑ i, Z i ω} + Q {ω | a ≤ -(∑ i, Z i ω)} := measure_union_le _ _
    _ ≤ _ := add_le_add hpos hneg
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

end AhlbergHoffman.Strict.R415.P4
