/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Parameter
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Vanishing variation at continuous endpoints -/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- For a bounded-variation coordinate, one genuine approach identifying its
right limit identifies the whole right limit within the selected set. -/
theorem continuousWithinAt_right_of_boundedVariation_seq {F : ℝ → ℝ} {s : Set ℝ}
    (hF : BoundedVariationOn F s) {a : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ s ∧ a < u n) (hut : Tendsto u atTop (𝓝 a))
    (hFu : Tendsto (fun n => F (u n)) atTop (𝓝 (F a))) :
    ContinuousWithinAt F (s ∩ Ici a) a := by
  obtain ⟨l, hl⟩ := hF.exists_tendsto_right a
  have hut' : Tendsto u atTop (𝓝[s ∩ Ioi a] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut (Eventually.of_forall hu)
  have heq : l = F a := tendsto_nhds_unique (hl.comp hut') hFu
  rw [heq] at hl
  apply continuousWithinAt_sdiff_self.mp
  have hs : (s ∩ Ici a) \ {a} = s ∩ Ioi a := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ici, mem_Ioi, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, hax⟩, hne⟩
      exact ⟨hx, lt_of_le_of_ne hax (Ne.symm hne)⟩
    · rintro ⟨hx, hax⟩
      exact ⟨⟨hx, hax.le⟩, ne_of_gt hax⟩
  rw [hs]
  exact hl

/-- The left-sided version of the preceding endpoint criterion. -/
theorem continuousWithinAt_left_of_boundedVariation_seq {F : ℝ → ℝ} {s : Set ℝ}
    (hF : BoundedVariationOn F s) {b : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ s ∧ u n < b) (hut : Tendsto u atTop (𝓝 b))
    (hFu : Tendsto (fun n => F (u n)) atTop (𝓝 (F b))) :
    ContinuousWithinAt F (s ∩ Iic b) b := by
  obtain ⟨l, hl⟩ := hF.exists_tendsto_left b
  have hut' : Tendsto u atTop (𝓝[s ∩ Iio b] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut (Eventually.of_forall hu)
  have heq : l = F b := tendsto_nhds_unique (hl.comp hut') hFu
  rw [heq] at hl
  apply continuousWithinAt_sdiff_self.mp
  have hs : (s ∩ Iic b) \ {b} = s ∩ Iio b := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Iio, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, hxb⟩, hne⟩
      exact ⟨hx, lt_of_le_of_ne hxb hne⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨hx, hxb.le⟩, ne_of_lt hxb⟩
  rw [hs]
  exact hl

theorem tendsto_variationOnFromTo_right_zero {F : ℝ → ℝ} {s : Set ℝ}
    (hF : BoundedVariationOn F s) {a : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ s ∧ a < u n) (hut : Tendsto u atTop (𝓝 a))
    (hFu : Tendsto (fun n => F (u n)) atTop (𝓝 (F a))) :
    Tendsto (fun n => variationOnFromTo F s a (u n)) atTop (𝓝 0) := by
  have hc := continuousWithinAt_right_of_boundedVariation_seq hF hu hut hFu
  have hv := (hF.tendsto_eVariationOn_Icc_zero_right hc).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut
      (Eventually.of_forall fun n => (hu n).1))
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hv
  simpa only [Function.comp_def, variationOnFromTo.eq_of_le _ _ (hu _).2.le,
    ENNReal.toReal_zero] using ht

theorem tendsto_variationOnFromTo_left_zero {F : ℝ → ℝ} {s : Set ℝ}
    (hF : BoundedVariationOn F s) {b : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ s ∧ u n < b) (hut : Tendsto u atTop (𝓝 b))
    (hFu : Tendsto (fun n => F (u n)) atTop (𝓝 (F b))) :
    Tendsto (fun n => variationOnFromTo F s (u n) b) atTop (𝓝 0) := by
  have hc := continuousWithinAt_left_of_boundedVariation_seq hF hu hut hFu
  have hv := (hF.tendsto_eVariationOn_Icc_zero_left hc).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut
      (Eventually.of_forall fun n => (hu n).1))
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hv
  simpa only [Function.comp_def, variationOnFromTo.eq_of_le _ _ (hu _).2.le,
    ENNReal.toReal_zero] using ht

/-- Summable domination by the circular variation estimate passes the vanishing endpoint variation through
the countable weighted parameter sum. -/
theorem tendsto_variationParam_right_zero {B : ℝ → Cocycle} {s : Set ℝ}
    {M : EdgeIndex → ℝ} (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e)) {a : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ s ∧ a < u n) (hut : Tendsto u atTop (𝓝 a))
    (hBu : ∀ e, Tendsto (fun n => edgeValue (B (u n)) e) atTop (𝓝 (edgeValue (B a) e))) :
    Tendsto (fun n => variationParam B s a (u n)) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n e => edgeCoeff e * variationOnFromTo (fun r => edgeValue (B r) e) s a (u n))
    (g := fun _ => (0 : ℝ)) hsum
    (fun e => by
      have he := tendsto_variationOnFromTo_right_zero (boundedVariation_edge hbound e) hu hut (hBu e)
      simpa only [mul_zero] using Tendsto.const_mul (edgeCoeff e) he)
    (Eventually.of_forall fun n e => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (edgeCoeff_pos e)]
      exact mul_le_mul_of_nonneg_left (abs_variationOnFromTo_le hM hbound e a (u n))
        (edgeCoeff_pos e).le)
  simpa only [variationParam, tsum_zero] using ht

/-- The upper endpoint has the same continuity property for cumulative
variation, with the fixed lower endpoint retained. -/
theorem tendsto_variationParam_at_upper {B : ℝ → Cocycle} {s : Set ℝ}
    {M : EdgeIndex → ℝ} (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e)) {a b : ℝ} {u : ℕ → ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hu : ∀ n, u n ∈ s ∧ u n < b)
    (hut : Tendsto u atTop (𝓝 b))
    (hBu : ∀ e, Tendsto (fun n => edgeValue (B (u n)) e) atTop (𝓝 (edgeValue (B b) e))) :
    Tendsto (fun n => variationParam B s a (u n)) atTop (𝓝 (variationParam B s a b)) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n e => edgeCoeff e * variationOnFromTo (fun r => edgeValue (B r) e) s (u n) b)
    (g := fun _ => (0 : ℝ)) hsum
    (fun e => by
      have he := tendsto_variationOnFromTo_left_zero (boundedVariation_edge hbound e) hu hut (hBu e)
      simpa only [mul_zero] using Tendsto.const_mul (edgeCoeff e) he)
    (Eventually.of_forall fun n e => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (edgeCoeff_pos e)]
      exact mul_le_mul_of_nonneg_left (abs_variationOnFromTo_le hM hbound e (u n) b)
        (edgeCoeff_pos e).le)
  have hdiff : Tendsto (fun n => variationParam B s a b - variationParam B s a (u n))
      atTop (𝓝 0) := by
    simpa only [← variationParam_sub hM hbound hsum ha (hu _).1 hb, tsum_zero] using ht
  have h := (tendsto_const_nhds (x := variationParam B s a b)).sub hdiff
  simpa only [sub_sub_cancel, sub_zero] using h

end AhlbergHoffman.A2.PartB.CornerFlux
