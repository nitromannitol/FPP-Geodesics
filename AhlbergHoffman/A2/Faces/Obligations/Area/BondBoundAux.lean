/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalkAux
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Auxiliary steps for the step bound of the column comparison

Part II, Section 5.2. Abstract estimate behind `abs_sum_integral_bond_le`, for
a cyclically indexed family of Lipschitz functions `U i, V i` of the step parameter (the two
interpolations on a step and on its projection):

* `bondBound_abs_sum_mul_le`: the pointwise estimate; the weights `w_i = (a_{σ i} + b_{σ i} - a_{σ⁻¹ i}
  - b_{σ⁻¹ i}) / 2` add to zero, so a common value can be subtracted from all `d_i`, and the
  total variation of the weights is at most the sum of the two cyclic variations;
* `bondBound_abs_sum_integral_le`: the integrated estimate `|Σ_i ∫ d_i dw_i| ≤ B (V₁ + V₂)`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open MeasureTheory Set Filter Topology

/-- The pointwise estimate: the weights `w_i` add to zero, so a common value `d i₀` may be
subtracted from all `d i`, and `Σ_i |w_i|` is at most the two cyclic variations of `a` and `b`. -/
theorem bondBound_abs_sum_mul_le {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i₀ : ι)
    (a b d : ι → ℝ) {B : ℝ} (hd : ∀ i, |d i - d i₀| ≤ B) :
    |∑ i, d i * ((a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2)| ≤
      B * (∑ i, |a (σ i) - a i| + ∑ i, |b (σ i) - b i|) := by
  have hB : 0 ≤ B := by simpa using hd i₀
  have hsum : ∑ i, ((a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ a, Equiv.sum_comp σ b, Equiv.sum_comp σ.symm a, Equiv.sum_comp σ.symm b]
    simp
  have h1 : ∑ i, d i * ((a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2) =
      ∑ i, (d i - d i₀) * ((a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  have h2 : ∀ i, |(a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2| ≤
      (|a (σ i) - a i| + |b (σ i) - b i| +
        (|a i - a (σ.symm i)| + |b i - b (σ.symm i)|)) / 2 := by
    intro i
    rw [abs_le]
    have e1 := le_abs_self (a (σ i) - a i)
    have e2 := neg_abs_le (a (σ i) - a i)
    have e3 := le_abs_self (b (σ i) - b i)
    have e4 := neg_abs_le (b (σ i) - b i)
    have e5 := le_abs_self (a i - a (σ.symm i))
    have e6 := neg_abs_le (a i - a (σ.symm i))
    have e7 := le_abs_self (b i - b (σ.symm i))
    have e8 := neg_abs_le (b i - b (σ.symm i))
    constructor <;> linarith
  have h3 : ∑ i, |a i - a (σ.symm i)| = ∑ i, |a (σ i) - a i| := by
    rw [← Equiv.sum_comp σ (fun i => |a i - a (σ.symm i)|)]
    simp
  have h4 : ∑ i, |b i - b (σ.symm i)| = ∑ i, |b (σ i) - b i| := by
    rw [← Equiv.sum_comp σ (fun i => |b i - b (σ.symm i)|)]
    simp
  have h5 : ∑ i, |(a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2| ≤
      ∑ i, |a (σ i) - a i| + ∑ i, |b (σ i) - b i| := by
    calc ∑ i, |(a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2|
        ≤ ∑ i, (|a (σ i) - a i| + |b (σ i) - b i| +
          (|a i - a (σ.symm i)| + |b i - b (σ.symm i)|)) / 2 :=
          Finset.sum_le_sum fun i _ => h2 i
      _ = ∑ i, |a (σ i) - a i| + ∑ i, |b (σ i) - b i| := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, h3, h4]
          ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(d i - d i₀) * ((a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2)|
      ≤ ∑ i, B * |(a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
    _ = B * ∑ i, |(a (σ i) + b (σ i) - (a (σ.symm i) + b (σ.symm i))) / 2| := by
        rw [Finset.mul_sum]
    _ ≤ B * (∑ i, |a (σ i) - a i| + ∑ i, |b (σ i) - b i|) :=
        mul_le_mul_of_nonneg_left h5 hB

/-- The derivative of a Lipschitz function of one variable is interval integrable. -/
theorem bondBound_intervalIntegrable_deriv {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (a b : ℝ) : IntervalIntegrable (deriv f) volume a b := by
  have hmeas : Measurable (deriv f) := measurable_deriv f
  have hb : ∀ t, ‖deriv f t‖ ≤ (K : ℝ) := fun t => norm_deriv_le_of_lipschitz hf
  exact (intervalIntegrable_const (c := (K : ℝ))).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

/-- A finite pointwise sum of interval integrable functions is interval integrable. -/
theorem bondBound_intervalIntegrable_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
  have := IntervalIntegrable.sum Finset.univ (fun i _ => h i)
  convert this using 1
  ext t
  simp [Finset.sum_apply]

/-- Halving preserves a Lipschitz bound. -/
theorem bondBound_lipschitz_half {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g) :
    LipschitzWith K (fun t => g t / 2) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h := hg.dist_le_mul s t
  rw [Real.dist_eq] at h ⊢
  rw [← sub_div, abs_div, abs_two]
  have := abs_nonneg (g s - g t)
  linarith

/-- The integrated estimate. Let `U i, V i` be Lipschitz functions of the step parameter `t ∈ [0, 1]`,
with `d_i = U i - V i` within `B` of `d_{i₀}` on `[0, 1]`, and with the total variations of the
cyclic differences `U (σ i) - U i` and `V (σ i) - V i` (summed in `i`) at most `V₁` and `V₂`. Then
`|Σ_i ∫ d_i · w_i'| ≤ B (V₁ + V₂)` for `w_i = (U (σ i) + V (σ i) - U (σ⁻¹ i) - V (σ⁻¹ i)) / 2`. -/
theorem bondBound_abs_sum_integral_le {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i₀ : ι)
    (U V : ι → ℝ → ℝ) {KU KV : NNReal} (hU : ∀ i, LipschitzWith KU (U i))
    (hV : ∀ i, LipschitzWith KV (V i)) {B V₁ V₂ : ℝ}
    (hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |(U i t - V i t) - (U i₀ t - V i₀ t)| ≤ B)
    (hV₁ : ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => U (σ i) t - U i t) t| ≤ V₁)
    (hV₂ : ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => V (σ i) t - V i t) t| ≤ V₂) :
    |∑ i, ∫ t in (0 : ℝ)..1, (U i t - V i t) *
        deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t| ≤
      B * (V₁ + V₂) := by
  have hB0 : 0 ≤ B := by simpa using hB i₀ 0 ⟨le_rfl, zero_le_one⟩
  have hWl : ∀ i, LipschitzWith (KU + KV + (KU + KV))
      (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) := fun i =>
    bondBound_lipschitz_half
      (g := fun t => U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t))
      (((hU _).add (hV _)).sub ((hU _).add (hV _)))
  have hPl : ∀ i, LipschitzWith (KU + KU) (fun t => U (σ i) t - U i t) := fun i =>
    (hU _).sub (hU _)
  have hQl : ∀ i, LipschitzWith (KV + KV) (fun t => V (σ i) t - V i t) := fun i =>
    (hV _).sub (hV _)
  have hint : ∀ i, IntervalIntegrable (fun t => (U i t - V i t) *
      deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t)
      volume 0 1 := fun i =>
    bondParts_intervalIntegrable_mul_deriv ((hU i).continuous.sub (hV i).continuous) (hWl i) 0 1
  have hPint : ∀ i, IntervalIntegrable (fun t => |deriv (fun t => U (σ i) t - U i t) t|)
      volume 0 1 := fun i => (bondBound_intervalIntegrable_deriv (hPl i) 0 1).abs
  have hQint : ∀ i, IntervalIntegrable (fun t => |deriv (fun t => V (σ i) t - V i t) t|)
      volume 0 1 := fun i => (bondBound_intervalIntegrable_deriv (hQl i) 0 1).abs
  have hae : ∀ᵐ t : ℝ, ∀ i, DifferentiableAt ℝ (U i) t ∧ DifferentiableAt ℝ (V i) t := by
    rw [ae_all_iff]
    intro i
    exact (hU i).ae_differentiableAt_real.and (hV i).ae_differentiableAt_real
  have hsumint : IntervalIntegrable (fun t => ∑ i, (U i t - V i t) *
      deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t)
      volume 0 1 := by
    exact bondBound_intervalIntegrable_sum hint
  have hGint : IntervalIntegrable (fun t => B *
      (∑ i, |deriv (fun t => U (σ i) t - U i t) t| +
        ∑ i, |deriv (fun t => V (σ i) t - V i t) t|)) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ B
    refine IntervalIntegrable.add ?_ ?_
    · exact bondBound_intervalIntegrable_sum hPint
    · exact bondBound_intervalIntegrable_sum hQint
  have hpoint : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      |∑ i, (U i t - V i t) *
        deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t| ≤
      B * (∑ i, |deriv (fun t => U (σ i) t - U i t) t| +
        ∑ i, |deriv (fun t => V (σ i) t - V i t) t|) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (hae.mono fun t ht htI => ?_)
    have hdW : ∀ i, deriv (fun t => (U (σ i) t + V (σ i) t -
        (U (σ.symm i) t + V (σ.symm i) t)) / 2) t =
        (deriv (U (σ i)) t + deriv (V (σ i)) t -
          (deriv (U (σ.symm i)) t + deriv (V (σ.symm i)) t)) / 2 := fun i =>
      ((((ht (σ i)).1.hasDerivAt.add (ht (σ i)).2.hasDerivAt).sub
        ((ht (σ.symm i)).1.hasDerivAt.add (ht (σ.symm i)).2.hasDerivAt)).div_const 2).deriv
    have hdP : ∀ i, deriv (fun t => U (σ i) t - U i t) t =
        deriv (U (σ i)) t - deriv (U i) t := fun i =>
      ((ht (σ i)).1.hasDerivAt.sub (ht i).1.hasDerivAt).deriv
    have hdQ : ∀ i, deriv (fun t => V (σ i) t - V i t) t =
        deriv (V (σ i)) t - deriv (V i) t := fun i =>
      ((ht (σ i)).2.hasDerivAt.sub (ht i).2.hasDerivAt).deriv
    simp only [hdW, hdP, hdQ]
    exact bondBound_abs_sum_mul_le σ i₀ (fun j => deriv (U j) t) (fun j => deriv (V j) t)
      (fun i => U i t - V i t) (fun i => hB i t htI)
  have hG : (∫ t in (0 : ℝ)..1, B * (∑ i, |deriv (fun t => U (σ i) t - U i t) t| +
        ∑ i, |deriv (fun t => V (σ i) t - V i t) t|)) =
      B * ((∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => U (σ i) t - U i t) t|) +
        ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => V (σ i) t - V i t) t|) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_add
      (bondBound_intervalIntegrable_sum hPint)
      (bondBound_intervalIntegrable_sum hQint),
      intervalIntegral.integral_finsetSum (fun i _ => hPint i),
      intervalIntegral.integral_finsetSum (fun i _ => hQint i)]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  calc |∫ t in (0 : ℝ)..1, ∑ i, (U i t - V i t) *
          deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t|
      ≤ ∫ t in (0 : ℝ)..1, |∑ i, (U i t - V i t) *
          deriv (fun t => (U (σ i) t + V (σ i) t - (U (σ.symm i) t + V (σ.symm i) t)) / 2) t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, B * (∑ i, |deriv (fun t => U (σ i) t - U i t) t| +
          ∑ i, |deriv (fun t => V (σ i) t - V i t) t|) :=
        intervalIntegral.integral_mono_ae_restrict zero_le_one hsumint.abs hGint hpoint
    _ = B * ((∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => U (σ i) t - U i t) t|) +
          ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun t => V (σ i) t - V i t) t|) := hG
    _ ≤ B * (V₁ + V₂) := mul_le_mul_of_nonneg_left (add_le_add hV₁ hV₂) hB0

end AhlbergHoffman.A2.Faces
