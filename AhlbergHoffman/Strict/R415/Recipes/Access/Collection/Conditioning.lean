/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Kernel
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Conditioning on observed coordinates of a product law

On a product probability
space `Π i, X i` with law `Q = infinitePi μ`, an event `E` is observed on `A` when membership
in `E` depends only on the coordinates in `A`.
* **Unused inputs.** A function of the coordinates outside `A` (an ordinary connector whose
  full input support misses every observation) keeps its law under the conditioning:
  `∫_E f = Q(E) · E f`.
* **Charged envelopes.** The kernel `K_A f` (keep `A`, integrate the rest) is the conditional
  mean of `f` given the coordinates in `A`: `∫⁻_E K_A f = ∫⁻_E f`. If `f` meets the observed
  coordinates only inside a smaller kept set `B` (its own test's observation), the kernel at
  `B` gives the same (`spatialKernel_congr`). With a finite mean the real forms agree too.
Both are proved with the measure-preserving merge map and Fubini; no regular conditional
distribution is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

variable {ι : Type*} {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

omit mX in
/-- The merged point agrees with the first argument on the kept coordinates. -/
theorem merge_apply_of_mem {A : Set ι} (x y : (i : ι) → X i) {i : ι} (hi : i ∈ A) :
    merge A x y i = x i := by
  simp only [merge, hi, ite_true]

omit mX in
/-- The merged point agrees with the second argument off the kept coordinates. -/
theorem merge_apply_of_notMem {A : Set ι} (x y : (i : ι) → X i) {i : ι} (hi : i ∉ A) :
    merge A x y i = y i := by
  simp only [merge, hi, ite_false]

/-- Membership in a set measurable for the coordinates in `A` depends only on them. -/
theorem mem_iff_of_measurableSet_iSup_comap {A : Set ι} {E : Set ((i : ι) → X i)}
    (hE : MeasurableSet[⨆ i ∈ A, MeasurableSpace.comap (fun x : (i : ι) → X i => x i) (mX i)] E)
    {x y : (i : ι) → X i} (hxy : ∀ i ∈ A, x i = y i) : x ∈ E ↔ y ∈ E := by
  have h := eq_of_measurable_iSup_comap
    (f := E.indicator fun _ => (1 : ℝ≥0∞)) ((measurable_const).indicator hE) hxy
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
  · exact iff_of_true hx hy
  · simp only [indicator_of_mem hx, indicator_of_notMem hy, one_ne_zero] at h
  · simp only [indicator_of_notMem hx, indicator_of_mem hy, zero_ne_one] at h
  · exact iff_of_false hx hy

variable (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Unused inputs keep their law**: if `E` is observed on `A` and `f`
depends only on the coordinates outside `A`, then `∫_E f = Q(E) · E f`. -/
theorem setIntegral_eq_measure_mul_integral {A : Set ι} {E : Set ((i : ι) → X i)}
    (hEm : MeasurableSet E) (hE : ∀ x y, (∀ i ∈ A, x i = y i) → (x ∈ E ↔ y ∈ E))
    {f : ((i : ι) → X i) → ℝ} (hf : AEStronglyMeasurable f (Measure.infinitePi μ))
    (hfA : ∀ x y, (∀ i, i ∉ A → x i = y i) → f x = f y) :
    ∫ x in E, f x ∂Measure.infinitePi μ =
      (Measure.infinitePi μ E).toReal * ∫ x, f x ∂Measure.infinitePi μ := by
  have hm := measurePreserving_merge μ A
  set Q := Measure.infinitePi μ
  have hpt : ∀ q : ((i : ι) → X i) × ((i : ι) → X i),
      E.indicator f (merge A q.1 q.2) = E.indicator (fun _ => (1 : ℝ)) q.1 * f q.2 := by
    intro q
    have hmem : merge A q.1 q.2 ∈ E ↔ q.1 ∈ E :=
      hE _ _ fun i hi => merge_apply_of_mem q.1 q.2 hi
    have hval : f (merge A q.1 q.2) = f q.2 := hfA _ _ fun i hi => merge_apply_of_notMem q.1 q.2 hi
    by_cases h : q.1 ∈ E
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, one_mul, hval]
    · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, zero_mul]
  have key : ∫ x, E.indicator f x ∂Q =
      ∫ q, E.indicator f (merge A q.1 q.2) ∂(Q.prod Q) := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hf.indicator hEm)
  rw [← integral_indicator hEm, key]
  simp_rw [hpt]
  rw [integral_prod_mul (fun x => E.indicator (fun _ => (1 : ℝ)) x) f,
    integral_indicator_const (1 : ℝ) hEm, smul_eq_mul, mul_one, measureReal_def]

/-- **The kernel is the conditional mean**: if `E` is observed on the
kept set `A`, then `∫⁻_E K_A f = ∫⁻_E f`. -/
theorem setLIntegral_spatialKernel {A : Set ι} {E : Set ((i : ι) → X i)}
    (hEm : MeasurableSet E) (hE : ∀ x y, (∀ i ∈ A, x i = y i) → (x ∈ E ↔ y ∈ E))
    {f : ((i : ι) → X i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in E, spatialKernel (Measure.infinitePi μ) A f x ∂Measure.infinitePi μ =
      ∫⁻ x in E, f x ∂Measure.infinitePi μ := by
  have hm := measurePreserving_merge μ A
  set Q := Measure.infinitePi μ
  have hpt : ∀ q : ((i : ι) → X i) × ((i : ι) → X i),
      E.indicator f (merge A q.1 q.2) =
        E.indicator (fun _ => (1 : ℝ≥0∞)) q.1 * f (merge A q.1 q.2) := by
    intro q
    have hmem : merge A q.1 q.2 ∈ E ↔ q.1 ∈ E :=
      hE _ _ fun i hi => merge_apply_of_mem q.1 q.2 hi
    by_cases h : q.1 ∈ E
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, zero_mul]
  have hFm : Measurable fun q : ((i : ι) → X i) × ((i : ι) → X i) =>
      E.indicator (fun _ => (1 : ℝ≥0∞)) q.1 * f (merge A q.1 q.2) :=
    ((measurable_const.indicator hEm).comp measurable_fst).mul (hf.comp (measurable_merge A))
  rw [← lintegral_indicator hEm, ← lintegral_indicator hEm, ← hm.lintegral_comp
    (hf.indicator hEm)]
  simp_rw [hpt]
  rw [lintegral_prod _ hFm.aemeasurable]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ E
  · simp only [indicator_of_mem h, one_mul]
    rfl
  · simp only [indicator_of_notMem h, zero_mul, lintegral_zero]

/-- The real form with a finite mean: `∫_E (K_A f).toReal = ∫_E f.toReal`. -/
theorem setIntegral_toReal_spatialKernel {A : Set ι} {E : Set ((i : ι) → X i)}
    (hEm : MeasurableSet E) (hE : ∀ x y, (∀ i ∈ A, x i = y i) → (x ∈ E ↔ y ∈ E))
    {f : ((i : ι) → X i) → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂Measure.infinitePi μ ≠ ∞) :
    ∫ x in E, (spatialKernel (Measure.infinitePi μ) A f x).toReal ∂Measure.infinitePi μ =
      ∫ x in E, (f x).toReal ∂Measure.infinitePi μ := by
  set Q := Measure.infinitePi μ
  have hK : Measurable (spatialKernel Q A f) := measurable_spatialKernel Q A hf
  have hKfin : ∫⁻ x, spatialKernel Q A f x ∂Q ≠ ∞ := by
    rw [lintegral_spatialKernel μ A hf]
    exact hfin
  have hlt : ∀ᵐ x ∂Q.restrict E, f x < ∞ :=
    ae_restrict_of_ae (ae_lt_top hf hfin)
  have hKlt : ∀ᵐ x ∂Q.restrict E, spatialKernel Q A f x < ∞ :=
    ae_restrict_of_ae (ae_lt_top hK hKfin)
  rw [integral_toReal hK.aemeasurable hKlt, integral_toReal hf.aemeasurable hlt,
    setLIntegral_spatialKernel μ hEm hE hf]

end AhlbergHoffman.Strict.R415.Recipes.Access
