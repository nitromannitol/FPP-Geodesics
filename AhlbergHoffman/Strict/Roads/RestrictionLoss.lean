/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedCost
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The Cauchy–Schwarz estimate for restriction loss

Restriction loses nothing whenever
the selected geodesic stays in the region. The cost of the local competitor
therefore only enters on the escape event.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem integral_indicator_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → ℝ}
    (hσ : MemLp σ 2 P) (hσ0 : ∀ ω, 0 ≤ σ ω) {E : Set Ω} (hE : MeasurableSet E) :
    (∫ ω, E.indicator σ ω ∂P) ≤
      Real.sqrt (∫ ω, σ ω ^ 2 ∂P) * Real.sqrt (P.real E) := by
  have hg : MemLp (E.indicator (fun _ : Ω => (1 : ℝ))) 2 P :=
    (memLp_const 1).indicator hE
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P hσ0) (ae_of_all P (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω))
    (by simpa only [ENNReal.ofReal_ofNat] using hσ)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have he : (fun ω => σ ω * E.indicator (fun _ : Ω => (1 : ℝ)) ω) = E.indicator σ := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, mul_one]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  have hpow : (fun ω => (E.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ (2 : ℝ)) =
      E.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hi : (∫ ω, E.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P) = P.real E := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rw [he, hpow, hi] at hh
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh

theorem integrable_restrictedCost_of_bound {P : Measure Config} [IsProbabilityMeasure P]
    {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} [Nonempty (RestrictedPath V u v)]
    {σ : Config → ℝ} (hσ : Integrable σ P)
    (hbound : ∀ ω, (restrictedCost V u v ω : ℝ) ≤ σ ω) :
    Integrable (fun ω => (restrictedCost V u v ω : ℝ)) P := by
  apply hσ.mono' (measurable_restrictedCost V u v).coe_nnreal_real.aestronglyMeasurable
  exact ae_of_all P (fun ω => by rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact hbound ω)

theorem restriction_loss_le {P : Measure Config} [IsProbabilityMeasure P]
    {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} [Nonempty (RestrictedPath V u v)]
    {σ : Config → ℝ} (hσ : MemLp σ 2 P) (hσ0 : ∀ ω, 0 ≤ σ ω)
    (hbound : ∀ ω, (restrictedCost V u v ω : ℝ) ≤ σ ω)
    (hT : Integrable (fun ω => (passageTime ω u v : ℝ)) P)
    {E : Set Config} (hE : MeasurableSet E)
    (hgood : ∀ᵐ ω ∂P, ω ∉ E → restrictedCost V u v ω = passageTime ω u v) :
    (∫ ω, (restrictedCost V u v ω : ℝ) - (passageTime ω u v : ℝ) ∂P) ≤
      Real.sqrt (∫ ω, σ ω ^ 2 ∂P) * Real.sqrt (P.real E) := by
  have hσi := hσ.integrable (by norm_num)
  have hi := integrable_restrictedCost_of_bound hσi hbound
  apply (integral_mono_ae (hi.sub' hT) (hσi.indicator hE) ?_).trans
    (integral_indicator_le_sqrt hσ hσ0 hE)
  filter_upwards [hgood] with ω hω
  by_cases he : ω ∈ E
  · rw [indicator_of_mem he]
    have hh := hbound ω
    have ht := NNReal.coe_nonneg (passageTime ω u v)
    linarith only [hh, ht]
  · rw [indicator_of_notMem he, hω he, sub_self]

end AhlbergHoffman.Strict.Roads
