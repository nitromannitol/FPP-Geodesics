/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Auxiliary steps for integration by parts on a closed walk

On one bond the two interpolations are piecewise linear with at most one kink each, so the product
rule integrates (fundamental theorem of calculus off a finite set):

* `bondParts_integral_add`: `∫₀¹ (u v' + v u') = u(1) v(1) - u(0) v(0)` for two bond interpolations
  `u, v` on the same bond length;
* `bondIntegral_add_swap`: for potentials dominated along the oriented step `xy`,
  `∫ f dg + ∫ g df = f y g y - f x g x`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

open MeasureTheory Set Filter Topology

/-- The first affine branch of the bond interpolation has derivative `-D`. -/
theorem bondParts_hasDerivAt_left (fx D t : ℝ) :
    HasDerivAt (fun s : ℝ => fx - s * D) (-D) t := by
  simpa using ((hasDerivAt_id t).mul_const D).const_sub fx

/-- The second affine branch of the bond interpolation has derivative `D`. -/
theorem bondParts_hasDerivAt_right (fy D t : ℝ) :
    HasDerivAt (fun s : ℝ => fy + s * D - D) D t := by
  simpa using (((hasDerivAt_id t).mul_const D).const_add fy).sub_const D

/-- Away from the kink the bond interpolation is differentiable. -/
theorem bondParts_differentiableAt_of_ne {fx fy D t : ℝ}
    (ht : fx - t * D ≠ fy + t * D - D) : DifferentiableAt ℝ (bondPath fx fy D) t := by
  have hl : ContinuousAt (fun s : ℝ => fx - s * D) t :=
    (bondParts_hasDerivAt_left fx D t).continuousAt
  have hr : ContinuousAt (fun s : ℝ => fy + s * D - D) t :=
    (bondParts_hasDerivAt_right fy D t).continuousAt
  rcases lt_or_gt_of_ne ht with h | h
  · have hev : ∀ᶠ s in 𝓝 t, fx - s * D < fy + s * D - D := hl.eventually_lt hr h
    have heq : bondPath fx fy D =ᶠ[𝓝 t] fun s : ℝ => fy + s * D - D :=
      hev.mono fun s hs => max_eq_right hs.le
    exact ((bondParts_hasDerivAt_right fy D t).congr_of_eventuallyEq heq).differentiableAt
  · have hev : ∀ᶠ s in 𝓝 t, fy + s * D - D < fx - s * D := hr.eventually_lt hl h
    have heq : bondPath fx fy D =ᶠ[𝓝 t] fun s : ℝ => fx - s * D :=
      hev.mono fun s hs => max_eq_left hs.le
    exact ((bondParts_hasDerivAt_left fx D t).congr_of_eventuallyEq heq).differentiableAt

/-- The bond interpolation is differentiable off a countable (indeed a subsingleton) exceptional set. -/
theorem bondParts_exists_countable (fx fy D : ℝ) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ t ∉ s, DifferentiableAt ℝ (bondPath fx fy D) t := by
  by_cases hD : D = 0
  · refine ⟨∅, countable_empty, fun t _ => ?_⟩
    have : bondPath fx fy D = fun _ => max fx fy := by
      funext s
      simp [hD, bondPath_zero_length]
    rw [this]
    exact differentiableAt_const _
  · refine ⟨{t | fx - t * D = fy + t * D - D}, ?_, fun t ht => ?_⟩
    · refine Set.Subsingleton.countable fun a ha b hb => ?_
      have h : (a - b) * (2 * D) = 0 := by
        simp only [Set.mem_ofPred_eq] at ha hb
        linarith
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact absurd (by linarith : D = 0) hD
    · exact bondParts_differentiableAt_of_ne ht

/-- The bond interpolation is Lipschitz with constant `|D|`. -/
theorem bondParts_lipschitz (fx fy D : ℝ) : LipschitzWith ‖D‖₊ (bondPath fx fy D) := by
  have hl : LipschitzWith ‖D‖₊ fun s : ℝ => fx - s * D := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have : dist (fx - a * D) (fx - b * D) = ‖D‖ * dist a b := by
      rw [Real.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        show fx - a * D - (fx - b * D) = -((a - b) * D) by ring, abs_neg, abs_mul, mul_comm]
    simpa using this.le
  have hr : LipschitzWith ‖D‖₊ fun s : ℝ => fy + s * D - D := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have : dist (fy + a * D - D) (fy + b * D - D) = ‖D‖ * dist a b := by
      rw [Real.dist_eq, Real.dist_eq, Real.norm_eq_abs, ← abs_mul]
      congr 1
      ring
    simpa using this.le
  have h := hl.max hr
  rw [max_self] at h
  exact h

/-- The product of a continuous function and the derivative of a Lipschitz function is interval
integrable. -/
theorem bondParts_intervalIntegrable_mul_deriv {u v : ℝ → ℝ} {K : NNReal} (hu : Continuous u)
    (hv : LipschitzWith K v) (a b : ℝ) :
    IntervalIntegrable (fun t => u t * deriv v t) volume a b := by
  have hmeas : Measurable (deriv v) := measurable_deriv v
  have hb : ∀ t, ‖deriv v t‖ ≤ (K : ℝ) := fun t => norm_deriv_le_of_lipschitz hv
  have hint : IntervalIntegrable (deriv v) volume a b :=
    (intervalIntegrable_const (c := (K : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  exact hint.continuousOn_mul hu.continuousOn

/-- Integration by parts for two bond interpolations on the same bond length. -/
theorem bondParts_integral_add (fx fy gx gy D : ℝ) :
    (∫ t in (0 : ℝ)..1, bondPath fx fy D t * deriv (bondPath gx gy D) t) +
        ∫ t in (0 : ℝ)..1, bondPath gx gy D t * deriv (bondPath fx fy D) t =
      bondPath fx fy D 1 * bondPath gx gy D 1 - bondPath fx fy D 0 * bondPath gx gy D 0 := by
  obtain ⟨s₁, hs₁, hd₁⟩ := bondParts_exists_countable fx fy D
  obtain ⟨s₂, hs₂, hd₂⟩ := bondParts_exists_countable gx gy D
  have hlu := bondParts_lipschitz fx fy D
  have hlv := bondParts_lipschitz gx gy D
  have hcu : Continuous (bondPath fx fy D) := hlu.continuous
  have hcv : Continuous (bondPath gx gy D) := hlv.continuous
  have h1 := bondParts_intervalIntegrable_mul_deriv hcu hlv 0 1
  have h2 := bondParts_intervalIntegrable_mul_deriv hcv hlu 0 1
  rw [← intervalIntegral.integral_add h1 h2]
  refine integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => bondPath fx fy D t * bondPath gx gy D t)
    (fun t => bondPath fx fy D t * deriv (bondPath gx gy D) t +
      bondPath gx gy D t * deriv (bondPath fx fy D) t) zero_le_one (hs₁.union hs₂)
    (hcu.mul hcv).continuousOn (fun t ht => ?_) (h1.add h2)
  have hu := DifferentiableAt.hasDerivAt (hd₁ t fun h => ht.2 (Or.inl h))
  have hv := DifferentiableAt.hasDerivAt (hd₂ t fun h => ht.2 (Or.inr h))
  exact (hu.fun_mul hv).congr_deriv (by ring)

/-- Integration by parts on one oriented step: for potentials dominated along the bond, `∫ f dg + ∫ g df`
is `f y g y - f x g x`. -/
theorem bondIntegral_add_swap (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ)
    (hf : |f x - f y| ≤ (passageTime ω x y : ℝ)) (hg : |g x - g y| ≤ (passageTime ω x y : ℝ)) :
    bondIntegral ω f g x y + bondIntegral ω g f x y = f y * g y - f x * g x := by
  have h := bondParts_integral_add (f x) (f y) (g x) (g y) (passageTime ω x y : ℝ)
  have h0 : bondPath (f x) (f y) (passageTime ω x y : ℝ) 0 = f x := bondPath_zero hf
  have h1 : bondPath (f x) (f y) (passageTime ω x y : ℝ) 1 = f y := bondPath_one hf
  have g0 : bondPath (g x) (g y) (passageTime ω x y : ℝ) 0 = g x := bondPath_zero hg
  have g1 : bondPath (g x) (g y) (passageTime ω x y : ℝ) 1 = g y := bondPath_one hg
  rw [h0, h1, g0, g1] at h
  exact h

end AhlbergHoffman.A2
