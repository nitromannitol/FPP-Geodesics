/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FillingBounds
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Coordinate variation as the integral of the absolute derivative -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The integral of the absolute derivative of a real BV function is bounded
by its total variation, including when its variation has a singular part. -/
theorem integral_abs_deriv_le_variation {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : BoundedVariationOn f (Icc a b)) :
    (∫ t in a..b, |deriv f t|) ≤ (eVariationOn f (Icc a b)).toReal := by
  let v : ℝ → ℝ := variationOnFromTo f (Icc a b) a
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hm : MonotoneOn v (Icc a b) := variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn ha
  have hvvar : eVariationOn v (Icc a b) = ENNReal.ofReal (v b - v a) := by
    simpa only [inter_self] using hm.eVariationOn_eq ha hb
  have hv : BoundedVariationOn v (Icc a b) := by
    rw [BoundedVariationOn, hvvar]
    exact ENNReal.ofReal_ne_top
  have hfu : BoundedVariationOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hvu : BoundedVariationOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdi := hfu.intervalIntegrable_deriv
  have hvi := hvu.intervalIntegrable_deriv
  have hp : MonotoneOn (fun t => v t + f t) (Icc a b) :=
    variationOnFromTo.add_self_monotoneOn hf.locallyBoundedVariationOn ha
  have hn : MonotoneOn (fun t => v t - f t) (Icc a b) :=
    variationOnFromTo.sub_self_monotoneOn hf.locallyBoundedVariationOn ha
  have hpoint : ∀ᵐ t ∂volume, t ∈ Ioo a b → |deriv f t| ≤ deriv v t := by
    filter_upwards [hfu.ae_differentiableAt_of_mem_uIcc, hvu.ae_differentiableAt_of_mem_uIcc]
      with t hft hvt ht
    have htcc : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2.le⟩
    have hp0 : 0 ≤ deriv (fun r => v r + f r) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hp.derivWithin_nonneg
    have hn0 : 0 ≤ deriv (fun r => v r - f r) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hn.derivWithin_nonneg
    change 0 ≤ deriv (v + f) t at hp0
    change 0 ≤ deriv (v - f) t at hn0
    rw [((hvt htcc).hasDerivAt.add (hft htcc).hasDerivAt).deriv] at hp0
    rw [((hvt htcc).hasDerivAt.sub (hft htcc).hasDerivAt).deriv] at hn0
    exact abs_le.mpr ⟨by linarith only [hp0], by linarith only [hn0]⟩
  have hle : (∫ t in a..b, |deriv f t|) ≤ ∫ t in a..b, deriv v t :=
    intervalIntegral.integral_mono_ae_restrict hab hdi.abs hvi (by
      rw [← restrict_Ioo_eq_restrict_Icc]
      change ∀ᵐ t ∂volume.restrict (Ioo a b), |deriv f t| ≤ deriv v t
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact hpoint)
  have hvm : MonotoneOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hvmem := hvm.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hm ha hb hab))] at hvmem
  have hend : v b - v a = (eVariationOn f (Icc a b)).toReal := by
    simp only [v, variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  exact hle.trans (hvmem.2.trans_eq hend)

/-- For a Lipschitz coordinate there is no singular variation: its total
variation is exactly the integral of its absolute derivative. -/
theorem eVariationOn_eq_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {C : ℝ≥0} (hf : LipschitzOnWith C f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, |deriv f t|) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hbv : BoundedVariationOn f (Icc a b) := by
    simpa only [inter_self] using hf.locallyBoundedVariationOn a b ha hb
  have hfu : LipschitzOnWith C f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdf := hfu.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  let v : ℝ → ℝ := fun t => ∫ r in a..t, |deriv f r|
  have hsub {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le hxy, uIcc_of_le hab]
    exact Icc_subset_Icc hx.1 hy.2
  have hinc (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |f y - f x| ≤ v y - v x := by
    have hfl : LipschitzOnWith C f (uIcc x y) := hf.mono (by
      rw [uIcc_of_le hxy]
      exact Icc_subset_Icc hx.1 hy.2)
    have hfund := hfl.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    have ha_y : uIcc a y ⊆ uIcc a b := by
      rw [uIcc_of_le hy.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hy.2
    have ha_x : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hx.2
    have hdiff : v y - v x = ∫ r in x..y, |deriv f r| :=
      intervalIntegral.integral_interval_sub_left (hdf.abs.mono_set ha_y) (hdf.abs.mono_set ha_x)
    rw [hdiff, ← hfund]
    exact intervalIntegral.abs_integral_le_integral_abs hxy
  apply le_antisymm
  · have h := eVariationOn_le_of_increment_bound hinc
    simpa only [v, intervalIntegral.integral_same, sub_zero] using h
  · rw [← ENNReal.ofReal_toReal hbv]
    exact ENNReal.ofReal_le_ofReal (integral_abs_deriv_le_variation hab hbv)

end AhlbergHoffman.A2.PartB.CornerFlux
