/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Parameter

/-! # The weighted interval identity for the affinely filled path -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Explicit formula for the scalar affine filling at a point of `[a,b]`. -/
theorem fillScalar_eq_formula (K : Set ℝ) (f : ℝ → ℝ) {a b t : ℝ} (ht : t ∈ Icc a b) :
    fillScalar K f a b t =
      if parameterGapLeft K t = parameterGapRight K t then f (parameterGapLeft K t)
      else ((parameterGapRight K t - t) / (parameterGapRight K t - parameterGapLeft K t)) *
          f (parameterGapLeft K t) +
        ((t - parameterGapLeft K t) / (parameterGapRight K t - parameterGapLeft K t)) *
          f (parameterGapRight K t) := by
  simp only [fillScalar, fillCocycle, min_eq_left ht.2, max_eq_right ht.1]
  split_ifs <;> rfl

section Identity

variable {K : Set ℝ} {L : ℝ} {f : EdgeIndex → ℝ → ℝ}

/-- Summed weights of the filled cumulative variations reproduce the parameter. -/
theorem tsum_fill_variation (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (hL : L ∈ K)
    (hs : ∀ y ∈ K, Summable (fun e => edgeCoeff e * variationOnFromTo (f e) K 0 y))
    (hid : ∀ y ∈ K, y = ∑' e, edgeCoeff e * variationOnFromTo (f e) K 0 y)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    Summable (fun e => edgeCoeff e *
      fillScalar K (fun r => variationOnFromTo (f e) K 0 r) 0 L t) ∧
    ∑' e, edgeCoeff e * fillScalar K (fun r => variationOnFromTo (f e) K 0 r) 0 L t = t := by
  obtain ⟨hlK, hrK, _, hlt, htr, _⟩ := parameterGap_bracket hK h0 hL ht
  simp only [fillScalar_eq_formula K _ ht]
  by_cases hlu : parameterGapLeft K t = parameterGapRight K t
  · simp only [hlu, ite_true]
    have htu : t = parameterGapRight K t := le_antisymm htr (hlu.symm.le.trans hlt)
    refine ⟨hs _ hrK, ?_⟩
    rw [← hid _ hrK, ← htu]
  · simp only [hlu, ite_false]
    have hlt' : parameterGapLeft K t < parameterGapRight K t := lt_of_le_of_ne (hlt.trans htr) hlu
    have hd : 0 < parameterGapRight K t - parameterGapLeft K t := sub_pos.mpr hlt'
    set l := parameterGapLeft K t
    set u := parameterGapRight K t
    have e1 : ∀ e, edgeCoeff e * (((u - t) / (u - l)) * variationOnFromTo (f e) K 0 l +
        ((t - l) / (u - l)) * variationOnFromTo (f e) K 0 u) =
        ((u - t) / (u - l)) * (edgeCoeff e * variationOnFromTo (f e) K 0 l) +
        ((t - l) / (u - l)) * (edgeCoeff e * variationOnFromTo (f e) K 0 u) := fun e => by ring
    simp only [e1]
    have sl := (hs l hlK).mul_left ((u - t) / (u - l))
    have su := (hs u hrK).mul_left ((t - l) / (u - l))
    refine ⟨sl.add su, ?_⟩
    rw [Summable.tsum_add sl su, tsum_mul_left, tsum_mul_left, ← hid l hlK, ← hid u hrK]
    field_simp
    ring

/-- The weighted interval identity for the affinely filled coordinates. -/
theorem weighted_interval_identity (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (hL : L ∈ K)
    (hKb : K ⊆ Icc 0 L)
    (hbv : ∀ e, BoundedVariationOn (f e) K)
    (hlip : ∀ e, LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩ (f e) K)
    (hs : ∀ y ∈ K, Summable (fun e => edgeCoeff e * variationOnFromTo (f e) K 0 y))
    (hid : ∀ y ∈ K, y = ∑' e, edgeCoeff e * variationOnFromTo (f e) K 0 y)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htL : t ≤ L) :
    t - s = ∑' e, edgeCoeff e *
      ∫ r in s..t, |deriv (fillScalar K (f e) 0 L) r| := by
  have hL0 : (0 : ℝ) ≤ L := (hKb hL).1
  let g : EdgeIndex → ℝ → ℝ := fun e => fillScalar K (f e) 0 L
  let v : EdgeIndex → ℝ → ℝ := fun e r => variationOnFromTo (f e) K 0 r
  let V : EdgeIndex → ℝ → ℝ := fun e => fillScalar K (v e) 0 L
  have hlipg (e : EdgeIndex) : LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
      (g e) (Icc 0 L) := lipschitzOnWith_fillScalar hK h0 hL (hlip e)
  have hint (e : EdgeIndex) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      IntervalIntegrable (fun r => |deriv (g e) r|) volume a b := by
    have hfu : LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
        (g e) (uIcc a b) :=
      (hlipg e).mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)
    exact hfu.absolutelyContinuousOnInterval.intervalIntegrable_deriv.abs
  have hmonoV : ∀ e, ∀ x ∈ Icc (0 : ℝ) L, ∀ y ∈ Icc (0 : ℝ) L, x ≤ y → V e x ≤ V e y := fun e =>
    fun x hx y hy hxy => monotoneOn_fillScalar hK h0 hL
      (variationOnFromTo.monotoneOn (hbv e).locallyBoundedVariationOn h0) hx hy hxy
  have hinc (e : EdgeIndex) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) L) (hy : y ∈ Icc (0 : ℝ) L)
      (hxy : x ≤ y) : |g e y - g e x| ≤ V e y - V e x :=
    fillScalar_increment_bound hK h0 hL (fun x hx y hy hxy =>
      variationOnFromTo.abs_sub_le_sub_of_le (hbv e).locallyBoundedVariationOn h0 hx hy hxy)
      hx hy hxy
  have hWle (e : EdgeIndex) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      ∫ r in a..b, |deriv (g e) r| ≤ V e b - V e a := by
    have hvar := eVariationOn_eq_integral_abs_deriv hab
      ((hlipg e).mono (Icc_subset_Icc ha hb))
    have h2 := eVariationOn_le_of_increment_bound (f := g e) (v := V e) (a := a) (b := b)
      (fun x hx y hy hxy => hinc e ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha.trans hy.1, hy.2.trans hb⟩ hxy)
    rw [hvar] at h2
    have hnn : 0 ≤ V e b - V e a :=
      (abs_nonneg _).trans (hinc e ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab)
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h2
  have hWnn (e : EdgeIndex) {a b : ℝ} (hab : a ≤ b) :
      0 ≤ ∫ r in a..b, |deriv (g e) r| :=
    intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  have hsumV (r : ℝ) (hr : r ∈ Icc 0 L) :
      Summable (fun e => edgeCoeff e * V e r) ∧ ∑' e, edgeCoeff e * V e r = r :=
    tsum_fill_variation hK h0 hL hs hid hr
  have hsumW {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      Summable (fun e => edgeCoeff e * ∫ r in a..b, |deriv (g e) r|) := by
    have hsd : Summable (fun e => edgeCoeff e * (V e b - V e a)) := by
      have := (hsumV b ⟨ha.trans hab, hb⟩).1.sub (hsumV a ⟨ha, hab.trans hb⟩).1
      simpa only [mul_sub] using this
    refine Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) hsd
    · exact mul_nonneg (edgeCoeff_pos e).le (hWnn e hab)
    · exact mul_le_mul_of_nonneg_left (hWle e ha hab hb) (edgeCoeff_pos e).le
  have hSle {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      ∑' e, edgeCoeff e * ∫ r in a..b, |deriv (g e) r| ≤ b - a := by
    have hsd : Summable (fun e => edgeCoeff e * (V e b - V e a)) := by
      have := (hsumV b ⟨ha.trans hab, hb⟩).1.sub (hsumV a ⟨ha, hab.trans hb⟩).1
      simpa only [mul_sub] using this
    calc _ ≤ ∑' e, edgeCoeff e * (V e b - V e a) :=
          (hsumW ha hab hb).tsum_le_tsum
            (fun e => mul_le_mul_of_nonneg_left (hWle e ha hab hb) (edgeCoeff_pos e).le) hsd
      _ = b - a := by
          simp only [mul_sub]
          rw [Summable.tsum_sub ((hsumV b ⟨ha.trans hab, hb⟩).1.congr fun e => by ring)
            ((hsumV a ⟨ha, hab.trans hb⟩).1.congr fun e => by ring)]
          rw [(hsumV b ⟨ha.trans hab, hb⟩).2, (hsumV a ⟨ha, hab.trans hb⟩).2]
  have hW0L (e : EdgeIndex) :
      ∫ r in (0:ℝ)..L, |deriv (g e) r| = variationOnFromTo (f e) K 0 L := by
    have hvar := eVariationOn_eq_integral_abs_deriv hL0 ((hlipg e).mono le_rfl)
    have hfill := eVariationOn_fillScalar_eq hK h0 hL hKb (hbv e)
    have h3 : ENNReal.ofReal (∫ r in (0:ℝ)..L, |deriv (g e) r|) = eVariationOn (f e) K :=
      hvar.symm.trans hfill
    have h4 := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_ofReal (hWnn e hL0)] at h4
    rw [h4, variationOnFromTo.eq_of_le _ _ hL0, inter_eq_left.mpr hKb]
  have hS0L : ∑' e, edgeCoeff e * ∫ r in (0:ℝ)..L, |deriv (g e) r| = L := by
    simp only [hW0L]
    exact (hid L hL).symm
  have hadd : ∑' e, edgeCoeff e * ∫ r in (0:ℝ)..L, |deriv (g e) r| =
      (∑' e, edgeCoeff e * ∫ r in (0:ℝ)..s, |deriv (g e) r|) +
      (∑' e, edgeCoeff e * ∫ r in s..t, |deriv (g e) r|) +
      (∑' e, edgeCoeff e * ∫ r in t..L, |deriv (g e) r|) := by
    have hs1 := hsumW (le_refl (0:ℝ)) hs0 (hst.trans htL)
    have hs2 := hsumW hs0 hst htL
    have hs3 := hsumW (hs0.trans hst) htL le_rfl
    rw [← Summable.tsum_add hs1 hs2, ← Summable.tsum_add (hs1.add hs2) hs3]
    congr 1
    funext e
    rw [← mul_add, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (hint e (le_refl 0) hs0 (hst.trans htL)) (hint e hs0 hst htL),
      intervalIntegral.integral_add_adjacent_intervals
      (hint e (le_refl 0) (hs0.trans hst) htL) (hint e (hs0.trans hst) htL le_rfl)]
  have b1 := hSle (le_refl (0:ℝ)) hs0 (hst.trans htL)
  have b2 := hSle hs0 hst htL
  have b3 := hSle (hs0.trans hst) htL le_rfl
  linarith only [hS0L, hadd, b1, b2, b3]

end Identity

end AhlbergHoffman.A2.PartB.CornerFlux
