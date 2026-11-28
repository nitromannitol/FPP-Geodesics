/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Counterclockwise
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder

/-! # Ordering a one-sided normal limit relative to a fixed distinct normal -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

theorem angleDiff_neg_left_of_pi_le {p s : Circle} (hs : Real.pi ≤ Circle.angleDiff p s) :
    Circle.angleDiff p s = Real.pi + Circle.angleDiff (-p) s := by
  let t := Circle.angleDiff p s
  have ht : t < 2 * Real.pi := Circle.angleDiff_lt_two_pi p s
  have hπ : Circle.exp Real.pi * p = -p := by
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, neg_one_mul]
  have he : Circle.exp (t - Real.pi) * (-p) = s := by
    rw [← hπ, ← mul_assoc, ← Circle.exp_add, sub_add_cancel]
    exact Circle.exp_angleDiff_mul
  have hh := angleDiff_exp_mul (-p) (t := t - Real.pi)
    ⟨sub_nonneg.mpr hs, by linarith only [ht, Real.pi_pos]⟩
  rw [he] at hh
  linarith only [hh]

theorem circle_ne_neg (p : Circle) : p ≠ -p := by
  intro he
  have hval : (p : ℂ) = -(p : ℂ) := congrArg (fun q : Circle => (q : ℂ)) he
  have hzero : (p : ℂ) = 0 := by
    have hre := congrArg Complex.re hval
    have him := congrArg Complex.im hval
    apply Complex.ext
    · simp only [Complex.neg_re] at hre
      change (p : ℂ).re = 0
      linarith only [hre]
    · simp only [Complex.neg_im] at him
      change (p : ℂ).im = 0
      linarith only [him]
  exact p.coe_ne_zero hzero

theorem eventually_argCCW_of_clockwise_tendsto {p q : Circle} {s : ℕ → Circle}
    (hhalf : ∀ n, Real.pi ≤ Circle.angleDiff p (s n))
    (hlim : Tendsto s atTop (𝓝 p)) (hqp : q ≠ p) :
    ∀ᶠ n in atTop, ArgCCW q (s n) p := by
  have hc := (continuousAt_angleDiff (-p) p (circle_ne_neg p)).tendsto.comp hlim
  have hval : Circle.angleDiff (-p) p = Real.pi := by
    simpa only [neg_neg] using angleDiff_neg (-p)
  have hsum : Tendsto (fun n => Real.pi + Circle.angleDiff (-p) (s n)) atTop
      (𝓝 (2 * Real.pi)) := by
    have hh := hc.const_add Real.pi
    rw [hval, show Real.pi + Real.pi = 2 * Real.pi by ring] at hh
    simpa only [Function.comp_def] using hh
  have htot : Tendsto (fun n => Circle.angleDiff p (s n)) atTop (𝓝 (2 * Real.pi)) := by
    convert hsum using 1
    funext n
    exact angleDiff_neg_left_of_pi_le (hhalf n)
  filter_upwards [(tendsto_order.mp htot).1 _ (Circle.angleDiff_lt_two_pi p q)] with n hn
  exact ((argCCW_iff_angleDiff (p := p) (s := q) (q := s n)).mpr
    ⟨Circle.angleDiff_pos hqp.symm, hn⟩).rotate

theorem eventually_argCCW_of_counterclockwise_tendsto {p q : Circle} {s : ℕ → Circle}
    (hhalf : ∀ n, ArgCCW (s n) (-p) p)
    (hlim : Tendsto s atTop (𝓝 p)) (hqp : q ≠ p) :
    ∀ᶠ n in atTop, ArgCCW p (s n) q := by
  have hhalfi (n : ℕ) : Real.pi ≤ Circle.angleDiff (p⁻¹) ((s n)⁻¹) := by
    have hh := (argCCW_inv_iff p.coe_ne_zero (-p).coe_ne_zero (s n).coe_ne_zero).mpr (hhalf n)
    have hh' : ArgCCW (p⁻¹) (-(p⁻¹)) ((s n)⁻¹) := by
      simpa only [Circle.coe_inv, Circle.coe_neg, inv_neg] using hh
    have ht := (argCCW_iff_angleDiff (p := p⁻¹) (s := -(p⁻¹)) (q := (s n)⁻¹)).mp hh'
    rw [angleDiff_neg] at ht
    exact ht.2.le
  have hlimi : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 (p⁻¹)) :=
    (continuous_inv.tendsto p).comp hlim
  have hne : q⁻¹ ≠ p⁻¹ := fun he => hqp (inv_injective he)
  filter_upwards [eventually_argCCW_of_clockwise_tendsto hhalfi hlimi hne] with n hn
  exact (argCCW_inv_iff q.coe_ne_zero (s n).coe_ne_zero p.coe_ne_zero).mp hn

theorem eventually_slopeCCW_of_counterclockwise_tendsto {μ : PlaneNorm}
    {r q : Plane →L[ℝ] ℝ} {s : ℕ → Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hq : IsSupporting μ q) (hs : ∀ n, IsSupporting μ (s n))
    (hhalf : ∀ n, SlopeCCW (s n) (-r) r) (hlim : Tendsto s atTop (𝓝 r)) (hqr : q ≠ r) :
    ∀ᶠ n in atTop, SlopeCCW r (s n) q := by
  let e := supportingCircle μ
  let p := e ⟨r, hr⟩
  let t : ℕ → Circle := fun n => e ⟨s n, hs n⟩
  let q' := e ⟨q, hq⟩
  have hsub : Tendsto (fun n : ℕ => (⟨s n, hs n⟩ : {r | IsSupporting μ r})) atTop
      (𝓝 ⟨r, hr⟩) := tendsto_subtype_rng.mpr hlim
  have htlim : Tendsto t atTop (𝓝 p) := (e.continuous.tendsto ⟨r, hr⟩).comp hsub
  have hthalf (n : ℕ) : ArgCCW (t n) (-p) p := by
    have hh := (supportingCircle_slopeCCW_iff μ ⟨s n, hs n⟩
      ⟨-r, isSupporting_neg hr⟩ ⟨r, hr⟩).mpr (hhalf n)
    rwa [supportingCircle_neg μ ⟨r, hr⟩ (isSupporting_neg hr)] at hh
  have hne : q' ≠ p := fun he => hqr (congrArg Subtype.val (e.injective he))
  filter_upwards [eventually_argCCW_of_counterclockwise_tendsto hthalf htlim hne] with n hn
  exact (supportingCircle_slopeCCW_iff μ ⟨r, hr⟩ ⟨s n, hs n⟩ ⟨q, hq⟩).mp hn

end AhlbergHoffman.A2.PartC.Barrier
