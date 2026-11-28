/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.DefectWindows
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.PeriodCosts

/-! # Selecting a uniformly bounded mean while holding phases fixed

The finite selector uses the original probability space. The bound has no
factor for the number of phases.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

theorem integral_finite_selection_le {Ω A : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (f : A → Ω → ℝ)
    (hf : ∀ a, Integrable (f a) Q) (φ : Ω → A) (hφ : Measurable[m] φ)
    (hc : ∀ a, Q[f a | m] =ᵐ[Q] fun _ => ∫ ω, f a ω ∂Q)
    (B : ℝ) (hB : ∀ a, (∫ ω, f a ω ∂Q) ≤ B) :
    (∫ ω, f (φ ω) ω ∂Q) ≤ B := by
  let E (a : A) : Set Ω := {ω | φ ω = a}
  have hE (a : A) : MeasurableSet[m] (E a) := hφ (measurableSet_singleton a)
  have heq : (fun ω => f (φ ω) ω) = fun ω => ∑ a, (E a).indicator (f a) ω := by
    funext ω
    symm
    rw [Finset.sum_eq_single (φ ω)]
    · exact Set.indicator_of_mem (show ω ∈ E (φ ω) from rfl) (f (φ ω))
    · intro a _ ha
      exact Set.indicator_of_notMem (show ω ∉ E a from Ne.symm ha) (f a)
    · simp
  have hi (a : A) : Integrable ((E a).indicator (f a)) Q :=
    (hf a).indicator (hm _ (hE a))
  have he (a : A) : (∫ ω, (E a).indicator (f a) ω ∂Q) =
      Q.real (E a) * ∫ ω, f a ω ∂Q := by
    rw [integral_indicator (hm _ (hE a)), ← setIntegral_condExp hm (hf a) (hE a)]
    rw [integral_congr_ae (ae_restrict_of_ae (hc a)), setIntegral_const, smul_eq_mul]
  have hsum : ∑ a, Q.real (E a) = 1 := by
    have hpoint : (fun ω => ∑ a, (E a).indicator (fun _ => (1 : ℝ)) ω) =
        fun _ => (1 : ℝ) := by
      funext ω
      simp only [E, Set.indicator, mem_ofPred_eq]
      simp
    have hint := congrArg (fun v : Ω → ℝ => ∫ ω, v ω ∂Q) hpoint
    rw [integral_finsetSum _ (fun a _ => (integrable_const (1 : ℝ)).indicator
      (hm _ (hE a)))] at hint
    simpa only [integral_indicator (hm _ (hE _)), setIntegral_const,
      smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, measureReal_restrict_apply_univ] using hint
  rw [heq, integral_finsetSum _ (fun a _ => hi a)]
  simp_rw [he]
  calc
    _ ≤ ∑ a, Q.real (E a) * B := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hB a) measureReal_nonneg
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
