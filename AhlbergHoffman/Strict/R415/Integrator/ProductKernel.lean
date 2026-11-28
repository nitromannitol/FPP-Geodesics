/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.World
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Product kernels with exact coordinate dependence

Generic merge and observation lemmas, kept apart from `Access.Kernel` so the gauge data
can use the same product construction without an import cycle.
Signed product integrals fix pointwise local versions.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

section Merge

variable {ι : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- Keep the coordinates in `A` from `x` and take the others from `y`. -/
def merge (A : Set ι) (x y : (i : ι) → X i) : (i : ι) → X i :=
  fun i => if i ∈ A then x i else y i

theorem measurable_merge (A : Set ι) :
    Measurable (fun q : ((i : ι) → X i) × ((i : ι) → X i) => merge A q.1 q.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ∈ A
  · simp only [merge, hi, ite_true]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [merge, hi, ite_false]
    exact (measurable_pi_apply i).comp measurable_snd

omit mX in
theorem preimage_merge_pi (A : Set ι) (s : Finset ι) (t : (i : ι) → Set (X i)) :
    (fun q : ((i : ι) → X i) × ((i : ι) → X i) => merge A q.1 q.2) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.filter (· ∈ A))) t ×ˢ Set.pi (↑(s.filter (· ∉ A))) t := by
  ext q
  simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter, merge]
  constructor
  · intro h
    refine ⟨fun i ⟨hs, hA⟩ => ?_, fun i ⟨hs, hA⟩ => ?_⟩
    · simpa only [hA, ite_true] using h i hs
    · simpa only [hA, ite_false] using h i hs
  · rintro ⟨h1, h2⟩ i hs
    by_cases hA : i ∈ A
    · simpa only [hA, ite_true] using h1 i ⟨hs, hA⟩
    · simpa only [hA, ite_false] using h2 i ⟨hs, hA⟩

/-- Merging two independent samples of a product law is again a sample of it. -/
theorem measurePreserving_merge (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set ι) :
    MeasurePreserving (fun q : ((i : ι) → X i) × ((i : ι) → X i) => merge A q.1 q.2)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  refine ⟨measurable_merge A, ?_⟩
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply (measurable_merge A) (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    preimage_merge_pi, Measure.prod_prod, Measure.infinitePi_pi μ (fun i _ => ht i),
    Measure.infinitePi_pi μ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ A) (fun i => μ i (t i))

/-- The product-integral (spatial-only) kernel: keep the coordinates in `A`,
integrate the others against `Q`. -/
def spatialKernel (Q : Measure ((i : ι) → X i)) (A : Set ι) (f : ((i : ι) → X i) → ℝ≥0∞)
    (x : (i : ι) → X i) : ℝ≥0∞ :=
  ∫⁻ y, f (merge A x y) ∂Q

theorem measurable_spatialKernel (Q : Measure ((i : ι) → X i)) [SFinite Q] (A : Set ι)
    {f : ((i : ι) → X i) → ℝ≥0∞} (hf : Measurable f) : Measurable (spatialKernel Q A f) :=
  (hf.comp (measurable_merge A)).lintegral_prod_right'

/-- The kernel has the same mean as the integrand (Fubini and `measurePreserving_merge`). -/
theorem lintegral_spatialKernel (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set ι) {f : ((i : ι) → X i) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, spatialKernel (Measure.infinitePi μ) A f x ∂Measure.infinitePi μ) =
      ∫⁻ x, f x ∂Measure.infinitePi μ := by
  have hm := measurePreserving_merge μ A
  unfold spatialKernel
  have h := lintegral_prod (μ := Measure.infinitePi μ) (ν := Measure.infinitePi μ)
    (fun q => f (merge A q.1 q.2)) (hf.comp (measurable_merge A)).aemeasurable
  simp only at h
  rw [← h]
  exact hm.lintegral_comp hf

/-- If `f` depends only on the coordinates in `M`, the kernel depends only on `A ∩ M`. -/
theorem spatialKernel_congr (Q : Measure ((i : ι) → X i)) {A B M : Set ι}
    (hAB : A ∩ M = B ∩ M) {f : ((i : ι) → X i) → ℝ≥0∞}
    (hf : ∀ x y, (∀ i ∈ M, x i = y i) → f x = f y) (x : (i : ι) → X i) :
    spatialKernel Q A f x = spatialKernel Q B f x := by
  unfold spatialKernel
  congr 1
  funext y
  apply hf
  intro i hi
  have hiff : i ∈ A ↔ i ∈ B := by
    constructor
    · intro hA
      exact ((Set.ext_iff.1 hAB i).1 ⟨hA, hi⟩).1
    · intro hB
      exact ((Set.ext_iff.1 hAB i).2 ⟨hB, hi⟩).1
  simp only [merge, hiff]

end Merge

/-! ### Dependence on an observed set -/

section Observation

variable {ι : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- A function measurable for the σ-algebra of the coordinates in `M` takes equal
values at two points agreeing on `M` (target with measurable singletons). -/
theorem eq_of_measurable_iSup_comap {M : Set ι} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : ((i : ι) → X i) → β}
    (hf : Measurable[⨆ i ∈ M, MeasurableSpace.comap (fun x : (i : ι) → X i => x i) (mX i)] f)
    {x y : (i : ι) → X i} (hxy : ∀ i ∈ M, x i = y i) : f x = f y := by
  let r : ((i : ι) → X i) → ((i : M) → X i) := fun z i => z i
  have hle : (⨆ i ∈ M, MeasurableSpace.comap (fun x : (i : ι) → X i => x i) (mX i)) ≤
      MeasurableSpace.comap r inferInstance := by
    refine iSup₂_le fun i hi => ?_
    have : (fun x : (i : ι) → X i => x i) = (fun z : (i : M) → X i => z ⟨i, hi⟩) ∘ r := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨i, hi⟩ : M)).comap_le
  have hmeas := (hf.mono hle le_rfl) (measurableSet_singleton (f y))
  obtain ⟨s, -, hs⟩ := hmeas
  have hr : r x = r y := funext fun i => hxy i i.2
  have hy : y ∈ r ⁻¹' s := by
    rw [hs]
    rfl
  have hx : x ∈ r ⁻¹' s := by
    simp only [mem_preimage] at hy ⊢
    rwa [hr]
  rw [hs] at hx
  exact hx

end Observation

section Signed

variable {ι : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- The literal sigma-algebra generated by the retained coordinates. -/
@[instance_reducible] def coordinateObservation (A : Set ι) : MeasurableSpace ((i : ι) → X i) :=
  ⨆ i ∈ A, MeasurableSpace.comap (fun ω => ω i) (mX i)

theorem coordinateObservation_le (A : Set ι) :
    coordinateObservation (X := X) A ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem coordinateObservation_union (A B : Set ι) :
    coordinateObservation (X := X) (A ∪ B) =
      coordinateObservation (X := X) A ⊔ coordinateObservation (X := X) B := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases hi with hi | hi
    · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
  · exact sup_le (iSup₂_le fun i hi => le_iSup₂_of_le i (Or.inl hi) le_rfl)
      (iSup₂_le fun i hi => le_iSup₂_of_le i (Or.inr hi) le_rfl)

theorem measurable_merge_observation (A : Set ι) :
    @Measurable (((i : ι) → X i) × ((i : ι) → X i)) ((i : ι) → X i)
      ((coordinateObservation (X := X) A).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun q => merge A q.1 q.2) := by
  refine @measurable_pi_iff _ _ _ ((coordinateObservation (X := X) A).prod
    MeasurableSpace.pi) _ _ |>.mpr fun i => ?_
  by_cases hi : i ∈ A
  · simp only [merge, hi, ite_true]
    have hm : Measurable[coordinateObservation (X := X) A] (fun ω => ω i) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)
    exact hm.comp measurable_fst
  · simp only [merge, hi, ite_false]
    exact (measurable_pi_apply i).comp measurable_snd

/-- Signed spatial-product expectation: keep A from x and integrate every
other coordinate. This is a pointwise function, including nonintegrable
sections, with the standard Bochner integral convention. -/
def signedKernel (Q : Measure ((i : ι) → X i)) (A : Set ι)
    (f : ((i : ι) → X i) → ℝ) (x : (i : ι) → X i) : ℝ :=
  ∫ y, f (merge A x y) ∂Q

theorem measurable_signedKernel (Q : Measure ((i : ι) → X i)) [SFinite Q]
    (A : Set ι) {f : ((i : ι) → X i) → ℝ} (hf : Measurable f) :
    Measurable[coordinateObservation (X := X) A] (signedKernel Q A f) :=
  (@StronglyMeasurable.integral_prod_right' _ _ ℝ (coordinateObservation (X := X) A)
    MeasurableSpace.pi Q _ _ _ (fun q => f (merge A q.1 q.2))
    (hf.comp (measurable_merge_observation A)).stronglyMeasurable).measurable

/-- Exact dependence of a product kernel; unlike a.e. uniqueness, this can
be evaluated at every deterministic phase template. -/
theorem signedKernel_dependsOn (Q : Measure ((i : ι) → X i)) (A M : Set ι)
    {f : ((i : ι) → X i) → ℝ}
    (hf : ∀ x y, (∀ i ∈ M, x i = y i) → f x = f y)
    (x x' : (i : ι) → X i) (hxx' : ∀ i ∈ A ∩ M, x i = x' i) :
    signedKernel Q A f x = signedKernel Q A f x' := by
  unfold signedKernel
  congr 1
  funext y
  apply hf
  intro i hi
  by_cases hA : i ∈ A
  · simp only [merge, hA, ite_true]
    exact hxx' i ⟨hA, hi⟩
  · simp only [merge, hA, ite_false]

theorem integrable_signedKernel (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : Set ι)
    {f : ((i : ι) → X i) → ℝ} (hf : Integrable f (Measure.infinitePi μ)) :
    Integrable (signedKernel (Measure.infinitePi μ) A f) (Measure.infinitePi μ) :=
  ((measurePreserving_merge μ A).integrable_comp_of_integrable hf).integral_prod_left

theorem integral_signedKernel (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : Set ι)
    {f : ((i : ι) → X i) → ℝ} (hfm : Measurable f) (hf : Integrable f (Measure.infinitePi μ)) :
    (∫ x, signedKernel (Measure.infinitePi μ) A f x ∂Measure.infinitePi μ) =
      ∫ x, f x ∂Measure.infinitePi μ := by
  have hm := measurePreserving_merge μ A
  have hi : Integrable (fun q => f (merge A q.1 q.2))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := hm.integrable_comp_of_integrable hf
  calc
    _ = ∫ q, f (merge A q.1 q.2) ∂(Measure.infinitePi μ).prod (Measure.infinitePi μ) :=
      (integral_prod _ hi).symm
    _ = _ := by
      conv_rhs => rw [← hm.map_eq]
      exact (integral_map_of_stronglyMeasurable hm.measurable hfm.stronglyMeasurable).symm

/-- Retaining A preserves membership of every event in its observation
sigma-algebra at every pair of samples. -/
theorem merge_mem_iff (A : Set ι) {s : Set ((i : ι) → X i)}
    (hs : MeasurableSet[coordinateObservation (X := X) A] s)
    (x y : (i : ι) → X i) : merge A x y ∈ s ↔ x ∈ s := by
  have hm : Measurable[coordinateObservation (X := X) A] (s.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hs
  have he := eq_of_measurable_iSup_comap hm
    (x := merge A x y) (y := x) (fun i hi => by simp only [merge, hi, ite_true])
  by_cases hx : x ∈ s <;> by_cases hmerge : merge A x y ∈ s <;>
    simp [hx, hmerge] at he ⊢

/-- This explicit product kernel is a version of conditional expectation.
Every hypothesis is a standard integrability/measurability premise; no
locality or covariance conclusion is supplied as an assumption. -/
theorem signedKernel_ae_condExp (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : Set ι)
    {f : ((i : ι) → X i) → ℝ} (hfm : Measurable f) (hf : Integrable f (Measure.infinitePi μ)) :
    signedKernel (Measure.infinitePi μ) A f =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[f | coordinateObservation (X := X) A] := by
  have hA := coordinateObservation_le (X := X) A
  have hki := integrable_signedKernel μ A hf
  apply ae_eq_condExp_of_forall_setIntegral_eq hA hf
    (fun _ _ _ => hki.integrableOn) _ (measurable_signedKernel _ A hfm).aestronglyMeasurable
  intro s hs _
  have hs' := hA _ hs
  have heq : signedKernel (Measure.infinitePi μ) A (s.indicator f) =
      s.indicator (signedKernel (Measure.infinitePi μ) A f) := by
    funext x
    unfold signedKernel
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      congr 1
      funext y
      exact indicator_of_mem ((merge_mem_iff A hs x y).mpr hx) f
    · rw [indicator_of_notMem hx]
      have he : (fun y => s.indicator f (merge A x y)) = fun _ => (0 : ℝ) := by
        funext y
        exact indicator_of_notMem (mt (merge_mem_iff A hs x y).mp hx) f
      rw [he, integral_zero]
  rw [← integral_indicator hs', ← heq, integral_signedKernel μ A (hfm.indicator hs')
    (hf.indicator hs'), integral_indicator hs']

end Signed

end AhlbergHoffman.Strict.R415.Recipes.Access

