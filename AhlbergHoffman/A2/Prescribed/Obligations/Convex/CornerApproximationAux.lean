/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Order.Monotone

/-!
# One-dimensional convex analysis for the smooth approximation of a corner endpoint

Let `f : ℝ → ℝ` be convex and continuous. Its right derivative `x ↦ f'_+(x)` is monotone, so it has at
most countably many discontinuities; at every other point `f` is differentiable. Consequently there are
points `t n ↓ 0` (respectively `t n ↑ 0`) at which `f` is differentiable and `f'(t n)` tends to the
right derivative `f'_+(0)` (respectively the left derivative `f'_-(0)`).
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

/-- At a continuity point of the right derivative, a convex function has a derivative. -/
theorem smoothApprox_hasDerivAt_of_continuousAt {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f) {x : ℝ}
    (hx : ContinuousAt (fun y => derivWithin f (Ioi y) y) x) :
    HasDerivAt f (derivWithin f (Ioi x) x) x := by
  have hx0 : x ∈ interior (univ : Set ℝ) := by simp
  have hLR := hc.leftDeriv_le_rightDeriv_of_mem_interior hx0
  have hy' : ∀ y, y < x → derivWithin f (Ioi y) y ≤ derivWithin f (Iio x) x := fun y hy =>
    (hc.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ x) hy).trans
      (hc.slope_le_leftDeriv_of_mem_interior (mem_univ y) hx0 hy)
  have hge : derivWithin f (Ioi x) x ≤ derivWithin f (Iio x) x := by
    have ht : Tendsto (fun y => derivWithin f (Ioi y) y) (𝓝[<] x)
        (𝓝 (derivWithin f (Ioi x) x)) := hx.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hy' y hy
  have heq : derivWithin f (Iio x) x = derivWithin f (Ioi x) x := le_antisymm hLR hge
  have hR := hc.hasDerivWithinAt_rightDeriv_of_mem_interior hx0
  have hL := hc.hasDerivWithinAt_leftDeriv_of_mem_interior hx0
  rw [heq] at hL
  have hU := hL.union hR
  rw [Iio_union_Ioi, compl_eq_univ_sdiff, hasDerivWithinAt_sdiff_singleton,
    hasDerivWithinAt_univ] at hU
  exact hU

/-- Differentiability points of a convex function approaching `0` from the right, with derivatives
tending to the right derivative at `0`. -/
theorem smoothApprox_exists_diffSeq_right {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f)
    (hf : Continuous f) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, DifferentiableAt ℝ f (t n)) ∧
      Tendsto (fun n => deriv f (t n)) atTop (𝓝 (derivWithin f (Ioi 0) 0)) := by
  set g : ℝ → ℝ := fun y => derivWithin f (Ioi y) y with hg
  have hmono : Monotone g := by
    have := hc.monotoneOn_rightDeriv
    simpa [interior_univ, monotoneOn_univ] using this
  have hcount := hmono.countable_not_continuousAt
  have hex : ∀ n : ℕ, ∃ x ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), ContinuousAt g x := by
    intro n
    by_contra hcon
    push Not at hcon
    have hcnt : (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).Countable := hcount.mono hcon
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose t ht hcont using hex
  have hpos : ∀ n, 0 < t n := fun n => (ht n).1
  have hlt : ∀ n, t n < 1 / ((n : ℝ) + 1) := fun n => (ht n).2
  have htlim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => (hpos n).le) (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hderiv : ∀ n, HasDerivAt f (g (t n)) (t n) := fun n =>
    smoothApprox_hasDerivAt_of_continuousAt hc (hcont n)
  refine ⟨t, hpos, htlim, fun n => (hderiv n).differentiableAt, ?_⟩
  have hd : ∀ n, deriv f (t n) = g (t n) := fun n => (hderiv n).deriv
  simp_rw [hd]
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  have hg0 : g 0 = sInf (slope f 0 '' {y | y ∈ (univ : Set ℝ) ∧ 0 < y}) :=
    hc.rightDeriv_eq_sInf_slope_of_mem_interior h0
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hmono (hpos n).le), fun a ha => ?_⟩
  -- upper bound: `g (t n) ≤ slope f (t n) h` and `slope f (t n) h → slope f 0 h`.
  have hne : (slope f 0 '' {y | y ∈ (univ : Set ℝ) ∧ 0 < y}).Nonempty :=
    ⟨_, 1, ⟨mem_univ _, one_pos⟩, rfl⟩
  have hlt' : sInf (slope f 0 '' {y | y ∈ (univ : Set ℝ) ∧ 0 < y}) < a := by rw [← hg0]; exact ha
  obtain ⟨_, ⟨h, ⟨-, hh⟩, rfl⟩, hha⟩ := exists_lt_of_csInf_lt hne hlt'
  have hcs : ContinuousAt (fun s : ℝ => slope f s h) 0 := by
    have e : (fun s : ℝ => slope f s h) = fun s => (f h - f s) / (h - s) := by
      funext s
      rw [slope_def_field]
    rw [e]
    exact (continuous_const.sub hf).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by simpa using hh.ne')
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), slope f s h < a := hcs.eventually (gt_mem_nhds hha)
  have hev2 := htlim.eventually hev1
  have hev3 : ∀ᶠ n in atTop, t n < h := htlim.eventually (gt_mem_nhds hh)
  filter_upwards [hev2, hev3] with n h2 h3
  exact (hc.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ h) h3).trans_lt h2

/-- Differentiability points of a convex function approaching `0` from the left, with derivatives
tending to the left derivative at `0`. -/
theorem smoothApprox_exists_diffSeq_left {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f)
    (hf : Continuous f) :
    ∃ t : ℕ → ℝ, (∀ n, t n < 0) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, DifferentiableAt ℝ f (t n)) ∧
      Tendsto (fun n => deriv f (t n)) atTop (𝓝 (derivWithin f (Iio 0) 0)) := by
  have hc' : ConvexOn ℝ univ (fun s : ℝ => f (-s)) := by
    have h := hc.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    rw [preimage_univ] at h
    exact h
  obtain ⟨s, hs0, hslim, hsd, hsderiv⟩ :=
    smoothApprox_exists_diffSeq_right hc' (hf.comp continuous_neg)
  refine ⟨fun n => -s n, fun n => neg_lt_zero.2 (hs0 n), ?_, fun n => ?_, ?_⟩
  · simpa using hslim.neg
  · have := differentiableAt_comp_neg.1 (hsd n)
    simpa using this
  · have hd : ∀ n, deriv f (-s n) = -deriv (fun x => f (-x)) (s n) := fun n => by
      rw [deriv_comp_neg f (s n)]
      ring
    simp_rw [hd]
    have hw : derivWithin (fun x => f (-x)) (Ioi 0) 0 = -derivWithin f (Iio 0) 0 := by
      have := derivWithin_comp_neg f (Ioi (0 : ℝ)) 0
      simpa using this
    have := hsderiv.neg
    rwa [hw, neg_neg] at this

end AhlbergHoffman.A2.Prescribed
