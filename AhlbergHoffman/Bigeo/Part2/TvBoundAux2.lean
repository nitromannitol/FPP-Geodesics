/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux

/-!
# Densities of finite modifications of a product probability measure

Proved product-measure identities for P2-11, with coordinate-dependent densities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_lintegral_product {ι X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A : Finset ι)
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ∏ i ∈ A, f i (ω i) ∂Measure.infinitePi (fun _ : ι => ν)) =
      ∏ i ∈ A, ∫⁻ t, f i t ∂ν := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun A _
    (iIndepFun_infinitePi hf) (fun i => (hf i).comp (measurable_pi_apply i))]
  exact Finset.prod_congr rfl fun i _ =>
    (measurePreserving_eval_infinitePi (fun _ : ι => ν) i).lintegral_comp (hf i)

open Classical in
/-- An arbitrary finite collection of normalized coordinate densities gives the product density. -/
theorem tv_finite_withDensity {ι X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A : Finset ι)
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (h1 : ∀ i, ∫⁻ t, f i t ∂ν = 1) :
    Measure.infinitePi (fun i => if i ∈ A then ν.withDensity (f i) else ν) =
      (Measure.infinitePi (fun _ : ι => ν)).withDensity (fun ω => ∏ i ∈ A, f i (ω i)) := by
  classical
  have hprob (i : ι) : IsProbabilityMeasure (ν.withDensity (f i)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have hprob' (i : ι) : IsProbabilityMeasure (if i ∈ A then ν.withDensity (f i) else ν) := by
    split_ifs <;> infer_instance
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  rw [withDensity_apply _ (.pi s.countable_toSet fun i _ => ht i), ← lintegral_indicator]
  let g : ι → X → ℝ≥0∞ := fun i =>
    (if i ∈ s then (t i).indicator (fun _ => 1) else fun _ => 1) *
      (if i ∈ A then f i else fun _ => 1)
  have hg (i : ι) : Measurable (g i) := by
    dsimp only [g]
    apply Measurable.mul
    · split_ifs
      · exact measurable_const.indicator (ht i)
      · exact measurable_const
    · split_ifs
      · exact hf i
      · exact measurable_const
  have heq : (Set.pi (s : Set ι) t).indicator (fun ω => ∏ i ∈ A, f i (ω i)) =
      fun ω => ∏ i ∈ A ∪ s, g i (ω i) := by
    funext ω
    by_cases hω : ω ∈ Set.pi (s : Set ι) t
    · rw [indicator_of_mem hω]
      calc
        (∏ i ∈ A, f i (ω i)) = ∏ i ∈ A, g i (ω i) := by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases his : i ∈ s
          · simp only [g, his, hi, ite_true, Pi.mul_apply, indicator_of_mem (hω i his), one_mul]
          · simp only [g, his, hi, ite_true, ite_false, Pi.mul_apply, one_mul]
        _ = ∏ i ∈ A ∪ s, g i (ω i) := by
          apply Finset.prod_subset Finset.subset_union_left
          intro i hi hni
          have his : i ∈ s := (Finset.mem_union.1 hi).resolve_left hni
          simp only [g, his, ite_true, Pi.mul_apply, hni, ite_false,
            indicator_of_mem (hω i his), mul_one]
    · rw [indicator_of_notMem hω]
      have hn : ∃ i ∈ s, ω i ∉ t i := by simpa only [mem_pi, not_forall, exists_prop, Finset.mem_coe] using hω
      obtain ⟨i, hi, hni⟩ := hn
      symm
      apply Finset.prod_eq_zero (Finset.mem_union_right A hi)
      simp only [g, hi, ite_true, Pi.mul_apply, indicator_of_notMem hni, zero_mul]
  rw [heq, tv_lintegral_product ν (A ∪ s) g hg]
  calc
    (∏ i ∈ A ∪ s, ∫⁻ x, g i x ∂ν) = ∏ i ∈ s, ∫⁻ x, g i x ∂ν := by
      symm
      apply Finset.prod_subset Finset.subset_union_right
      intro i _ his
      have hia : i ∈ A := by simpa only [Finset.mem_union, his, or_false] using ‹i ∈ A ∪ s›
      simp only [g, his, hia, ite_false, ite_true, Pi.mul_apply, one_mul, h1]
    _ = ∏ i ∈ s, (if i ∈ A then ν.withDensity (f i) else ν) (t i) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hia : i ∈ A
      · simp only [g, hi, hia, ite_true, Pi.mul_apply, withDensity_apply _ (ht i)]
        rw [← lintegral_indicator (ht i)]
        congr 1
        funext x
        by_cases hx : x ∈ t i <;> simp [hx]
      · simp only [g, hi, hia, ite_true, ite_false, Pi.mul_apply, mul_one]
        rw [lintegral_indicator (ht i), setLIntegral_const, one_mul]
  exact .pi s.countable_toSet fun i _ => ht i

end AhlbergHoffman.Bigeo.Part2
